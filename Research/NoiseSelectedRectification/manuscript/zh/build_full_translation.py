"""Build a structure-matched Chinese reading draft from the English TeX.

Translation runs only against the locally installed Ollama model.  Formulae,
labels, citations, and display environments are protected and checked.
The output is a reading aid, not a substitute for author proof review.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "en" / "main.tex"
TARGET = ROOT / "zh" / "main_full.tex"
CACHE = ROOT / "zh" / "translation_cache.json"
URL = "http://127.0.0.1:11434/api/generate"

PROTECTED = re.compile(
    r"\\begin\{(?:equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}"
    r".*?\\end\{(?:equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}"
    r"|\\\[.*?\\\]|\\\(.*?\\\)"
    r"|(?<!\\)\$(?:\\.|[^$])*\$"
    r"|\\(?:begin|end|label|ref|eqref|pageref|cite|includegraphics|bibitem)"
    r"(?:\[[^\]]*\])?\{[^{}]*\}",
    re.DOTALL,
)
PLACEHOLDER = re.compile(r"ZXQ\d+QXZ")

SYSTEM = (
    "Translate English prose of a pure-mathematics dynamical-systems paper "
    "into accurate, fluent Simplified Chinese. Output translation only. "
    "Never change, omit, or duplicate any ZXQ-number-QXZ placeholder. "
    "A placeholder already includes any needed math delimiters; never put $ around it. "
    "Preserve all remaining LaTeX commands and braces verbatim. "
    "Terminology: profile=剖面函数, fibre=纤维, sheet=非紧分支, "
    "base coordinate=基坐标, selected=被选中, preimage=原像, "
    "root cell=根胞, evidence=证据量, supercritical=超临界, "
    "parabolic=抛物型, basin=吸引域, normalizer=归一化常数. "
    "Do not explain or add mathematical claims."
)


def protect(block: str) -> tuple[str, list[str]]:
    saved: list[str] = []

    def replacement(match: re.Match[str]) -> str:
        key = f"ZXQ{len(saved)}QXZ"
        saved.append(match.group())
        return key

    return PROTECTED.sub(replacement, block), saved


def request_translation(block: str, attempt: int) -> str:
    if attempt:
        block = (
            "Every ZXQ token below is mandatory. Explicitly include each one exactly once, "
            "even if it looks redundant.\n" + block
        )
    data = json.dumps({
        "model": "qwen3.5:4b",
        "system": SYSTEM,
        "prompt": block,
        "stream": False,
        "think": False,
        "options": {"temperature": 0 if attempt == 0 else 0.2 * attempt, "num_ctx": 4096},
    }).encode()
    request = urllib.request.Request(
        URL, data=data, headers={"Content-Type": "application/json"}
    )
    with urllib.request.urlopen(request, timeout=240) as response:
        return json.load(response)["response"].strip()


def translate(block: str, cache: dict[str, str]) -> str:
    trailing = re.search(r"(\s*\\end\{[^{}]*\}\s*)$", block)
    if trailing and trailing.start() > 0:
        return translate(block[:trailing.start()], cache) + trailing.group()
    leading = re.match(
        r"^(\s*\\(?:begin|end|label)\{[^{}]*\}(?:\[[^\]]*\])?\s*)",
        block,
    )
    if leading and leading.end() < len(block):
        return leading.group() + translate(block[leading.end():], cache)
    if not re.search(r"[A-Za-z]{3}", block):
        return block
    masked, saved = protect(block)
    # Mathematical displays and bibliography are left byte-for-byte intact.
    if not re.search(r"[A-Za-z]{3}", PLACEHOLDER.sub("", masked)):
        return block
    digest = hashlib.sha256(block.encode()).hexdigest()
    if digest in cache and not ("$$" in cache[digest] and "$$" not in block):
        return cache[digest]
    for attempt in range(3):
        result = request_translation(masked, attempt)
        result = re.sub(r"\$\s*(ZXQ\d+QXZ)\s*\$", r"\1", result)
        expected = [f"ZXQ{i}QXZ" for i in range(len(saved))]
        actual = PLACEHOLDER.findall(result)
        if sorted(actual) != sorted(expected):
            continue
        for index, original in enumerate(saved):
            result = result.replace(expected[index], original, 1)
        # A translator must never drop structural commands.
        structure = r"\\(?:begin|end|label|ref|eqref|cite|section|subsection|paragraph)"
        if re.findall(structure, result) != re.findall(structure, block):
            continue
        cache[digest] = result
        return result
    # Long figure captions and proof paragraphs sometimes cause the small local
    # model to duplicate a placeholder. Retry as two syntax-safe pieces.
    if len(masked) > 120:
        candidates = [match.start() for match in re.finditer(r"\n|\. ", masked)]
        if candidates:
            middle = min(candidates, key=lambda point: abs(point - len(masked) // 2))
            cut = middle + (1 if masked[middle] == "\n" else 2)
            left, right = masked[:cut], masked[cut:]
            for number, original in enumerate(saved):
                token = f"ZXQ{number}QXZ"
                left = left.replace(token, original)
                right = right.replace(token, original)
            return translate(left, cache) + translate(right, cache)
    raise RuntimeError(
        f"translation failed structural checks: {block[:120]!r}; "
        f"masked: {masked[:300]!r}; last: {result[:500]!r}; "
        f"expected={expected!r}, actual={actual!r}"
    )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()
    source = SOURCE.read_text(encoding="utf-8")
    start = source.index(r"\begin{document}")
    body = source[start:]
    blocks = re.split(r"(\n\s*\n)", body)
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    output: list[str] = []
    translated = 0
    bibliography = False
    for index, block in enumerate(blocks):
        if r"\begin{thebibliography}" in block:
            bibliography = True
        if bibliography or block.isspace() or not block:
            output.append(block)
            continue
        # Preserve explicit mathematical displays and TeX-only blocks.
        result = translate(block, cache)
        output.append(result)
        if result != block:
            translated += 1
        if translated % 10 == 0 and translated:
            CACHE.write_text(json.dumps(cache, ensure_ascii=False, indent=2) + "\n")
            print(f"translated {translated} blocks, source block {index}/{len(blocks)}", flush=True)
        if args.limit and translated >= args.limit:
            break
    CACHE.write_text(json.dumps(cache, ensure_ascii=False, indent=2) + "\n")
    if args.limit:
        print("sample-only run; no complete TeX file written", flush=True)
        return
    preamble = source[:start]
    preamble = preamble.replace(
        r"\documentclass[11pt]{article}", r"\documentclass[UTF8,11pt]{ctexart}", 1
    )
    preamble = preamble.replace(
        r"\title{Preimage Selection and Parabolic Dynamics on a Noncompact Hitting Layer}",
        r"\title{非紧命中层上的原像选择与抛物型动力学}",
    )
    preamble = preamble.replace(r"\renewcommand{\figurename}{Fig.}", "")
    preamble = preamble.replace(r"\usepackage{graphicx}", r"\usepackage{graphicx}" + "\n" + r"\usepackage{float}")
    for english, chinese in (
        ("Theorem", "定理"), ("Proposition", "命题"),
        ("Lemma", "引理"), ("Corollary", "推论"), ("Remark", "注"),
    ):
        preamble = preamble.replace("{" + english + "}", "{" + chinese + "}")
    rendered = preamble + "".join(output)
    # The local translator can surround an already protected display with $.
    # Such wrappers are TeX-invalid; remove only those exact patterns.
    rendered = rendered.replace(r"$\[", r"\[").replace(r"\]$", r"\]")
    rendered = re.sub(r"\$(\\begin\{(?:figure|equation)\}(?:\[[^\]]*\])?)\$?", r"\1", rendered)
    rendered = re.sub(r"(\\end\{(?:figure|equation)\})\$", r"\1", rendered)
    rendered = rendered.replace("../figures/Fig1.pdf", "../figures/fibre_selection_zh.pdf")
    caption = (
        r"\caption{几何、证据量阶数与被选中的轨道。"
        r"(a) 对可容许的非周期剖面函数 $g_a(x)=(1+\tfrac14\tanh x)\sin x$，"
        r"绘出精确残差能量 $|F_{g_a}(x,y)|^2=y^2[g_a(x)^2+(y-1)^2]$ 的等高线。"
        r"零集由非紧分支 $S=\R\times\{0\}$ 和孤立原像 "
        r"$P_{g_a}=\{(z,1):z\in\pi\mathbb Z\}$ 组成；等高线不是后验样本。"
        r"(b) 已证明的未归一化 sheet 证据量 $\asymp\eps$ 与根胞总证据量"
        r"$O(\eps^2)$ 的双对数阶数参考线。截距仅作示意，且此图不绘制外部"
        r"$o(\eps)$ 界。(c) 三个示例正初值 $u$ 下的精确标量流"
        r"$\Phi_t(u)=u/\sqrt{1+2tu^2}$。实线与虚线对应相反的奇偶轨道；"
        r"被选中的向量轨道为 $\pm b_g\Phi_t(U)$，其中"
        r"$b_g=(-g(0),1)$（定理~\ref{thm:selected-flow-paths}）。"
        r"这些曲线是解析说明，并非数值轨道数据。}" + "\n"
    )
    rendered = re.sub(
        r"\\caption\{.*?(?=\\label\{fig:fibre-selection\})",
        lambda _: caption,
        rendered,
        count=1,
        flags=re.DOTALL,
    )
    rendered = rendered.replace(
        r"方程组 $$\dot V=-2V^3$, $V(0)=u$$ 的解为",
        r"方程 $\dot V=-2V^3$、$V(0)=u$ 的解为",
    ).replace(
        r"$$|x_{n-1}|\le\|g\|_\infty\eps R(1+\eps R)$$",
        r"$|x_{n-1}|\le\|g\|_\infty\eps R(1+\eps R)$",
    )
    def translate_title(match: re.Match[str]) -> str:
        english = match.group(2)
        chinese = translate(english, cache)
        return match.group(1) + chinese + "]"
    rendered = re.sub(
        r"(\\begin\{(?:theorem|proposition|lemma|corollary|remark|proof)\}\[)([^\]]+)\]",
        translate_title,
        rendered,
        flags=re.DOTALL,
    )
    rendered = rendered.replace(
        "其原像包含一个非紧的一维截面以及有限个或可数个孤立的两维截面点。",
        "其原像包含一个非紧的余维一分支，以及有限个或可数个孤立的余维二原像点。",
    ).replace(
        r"\begin{abstract}", r"\begin{abstract}\emergencystretch=2em",
    ).replace(
        r"令 $g:\R\to\R$ 等于 $C^{3}$",
        r"令 $g:\R\to\R$ 为 $C^{3}$ 函数",
    ).replace(
        "时间 regime", "时间尺度",
    ).replace(
        "斜乘动力学", "斜积动力学",
    ).replace(
        r"$\eqref{eq:sheet-limit}--\eqref{eq:exterior-bound}$",
        r"\eqref{eq:sheet-limit}--\eqref{eq:exterior-bound}",
    ).replace(
        "被选中击中层上的正交坐标律", "被选中击中层上的法向坐标律",
    ).replace(
        "精确吸引域中的尖锐抛物型动力学", "吸引域上的抛物型动力学",
    )
    rendered = rendered.replace(
        r"""假设 $g$ 是连续的。固定 $R>0$，令
$M_R=\max\{1,\sup_{|x|\le R}|g(x)|\}$，
$\delta_R=\min\{1/4,R/(2M_R)\}$，以及
$\eta_R=\min\{\delta_R/(1+\delta_R),R/(2M_R)\}$，并设
$V_R=(-R,R)\times(-\eta_R,\eta_R)$。存在一个常数
$C_R<\infty$，仅依赖于 $R$ 和 $g$，使得""",
        r"""假设 $g$ 是连续的。固定 $R>0$，令
\[
\begin{aligned}
M_R&=\max\{1,\sup_{|x|\le R}|g(x)|\},\\
\delta_R&=\min\{1/4,R/(2M_R)\},\\
\eta_R&=\min\{\delta_R/(1+\delta_R),R/(2M_R)\},
\end{aligned}
\qquad V_R=(-R,R)\times(-\eta_R,\eta_R).
\]
存在一个常数 $C_R<\infty$，仅依赖于 $R$ 和 $g$，使得""",
    )
    rendered = rendered.replace(
        r"""假设 $g$ 是连续且全局有界的，并写出
$M_\infty:=\sup_{x\in\mathbb R}|g(x)|<\infty$。那么
具有 $\mathcal A(p_0):=\{z\in\mathbb R^2:F_g^n(z)\to p_0\}$，""",
        r"""假设 $g$ 是连续且全局有界的，并记
$M_\infty:=\sup_{x\in\mathbb R}|g(x)|<\infty$。
令 $\mathcal A(p_0):=\{z\in\mathbb R^2:F_g^n(z)\to p_0\}$，则""",
    )
    rendered = rendered.replace(
        r"假设 $g$ 是连续且全局有界的。令 $E:=\bigcup_{j\ge0}p^{-j}(\{0\})$，其中 $p(y)=y(y-1)$，并设 \[",
        "假设 $g$ 是连续且全局有界的。令\n"
        r"$E:=\bigcup_{j\ge0}p^{-j}(\{0\})$，其中 $p(y)=y(y-1)$，并设"
        "\n" + r"\[",
    )
    rendered = re.sub(
        r"(\\\]|\\end\{(?:equation|align)\*?\})[，。；]",
        r"\1",
        rendered,
    )
    rendered = rendered.replace(
        "uniformly for $|u|\\le R$", "对 $|u|\\le R$ 一致",
    )
    for old, new in (
        ("两种目标 regime（注：此处\"regimes\"译为“状态”或“模式”，根据上下文指代两种动力学行为）", "两种目标尺度"),
        ("同时小噪声 regime", "同时小噪声尺度"),
        ("两种路径 regime", "两种路径尺度"),
        ("目标 regime", "目标尺度"),
        ("首次进入 regime", "首次进入尺度"),
        ("一个非紧分支（sheet）", "一个非紧分支"),
        ("非紧分支（sheet）积分", "非紧分支积分"),
        ("未归一化 sheet 证据量", "未归一化的非紧分支证据量"),
        ("被选中的正态律", "被选中的法向律"),
        ("非紧支集：尾部、检验与常数", "非紧装配：尾部、检验函数与常数"),
    ):
        rendered = rendered.replace(old, new)
    CACHE.write_text(json.dumps(cache, ensure_ascii=False, indent=2) + "\n")
    TARGET.write_text(rendered, encoding="utf-8")
    print(f"wrote {TARGET}; translated {translated} blocks", flush=True)


if __name__ == "__main__":
    main()
