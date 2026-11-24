"""Build a vector figure from the manuscript's exact model and scalar flow.

Panel (a) uses the admissible nonperiodic example, not a generic profile.
Panel (b) shows order guides, not measured evidence; (c) is an exact flow.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager


OUTPUT_DIR = Path(__file__).resolve().parent
INK, BLUE, RUST, GRAY = "#202a32", "#245978", "#a55a27", "#6a737a"


def profile(x: np.ndarray) -> np.ndarray:
    return (1.0 + 0.25 * np.tanh(x)) * np.sin(x)


def flow(t: np.ndarray, u: float) -> np.ndarray:
    return u / np.sqrt(1.0 + 2.0 * t * u * u)


def labels(chinese: bool) -> dict[str, str]:
    if chinese:
        return {
            "geometry": "(a) 一步原像与残差能量",
            "orders": "(b) 未归一化证据量的阶",
            "dynamics": "(c) 选中初态的抛物流",
            "x": "纤维坐标 $x$", "y": "基坐标 $y$",
            "sheet": "非紧分支 $S$", "roots": "孤立原像 $P_{g_a}$",
            "sheet_order": "sheet: $\\varepsilon$",
            "root_order": "根胞上界: $C\\varepsilon^2$",
            "order_note": "常数与截距仅示意",
            "flow_note": "$\\dot u=-u^3$；奇次轨道取相反号",
            "noise": "噪声尺度 $\\varepsilon$", "guide": "阶数参考线",
            "time": "缩放时间 $t=n\\varepsilon^2$",
        }
    return {
        "geometry": "(a) One-step fibre and residual energy",
        "orders": "(b) Unnormalised evidence orders",
        "dynamics": "(c) Selected parabolic flow",
        "x": "fibre coordinate $x$", "y": "base coordinate $y$",
        "sheet": "noncompact branch $S$", "roots": "isolated preimages $P_{g_a}$",
        "sheet_order": "sheet: $\\varepsilon$",
        "root_order": "root upper bound: $C\\varepsilon^2$",
        "order_note": "Constants and intercepts are illustrative",
        "flow_note": "$\\dot u=-u^3$; odd paths have the opposite sign",
        "noise": "noise scale $\\varepsilon$", "guide": "order guide",
        "time": "scaled time $t=n\\varepsilon^2$",
    }


def geometry(ax: plt.Axes, text: dict[str, str]) -> None:
    x = np.linspace(-2.28 * np.pi, 2.28 * np.pi, 620)
    y = np.linspace(-0.40, 1.48, 340)
    xx, yy = np.meshgrid(x, y)
    energy = yy**2 * (profile(xx) ** 2 + (yy - 1.0) ** 2)
    ax.contour(xx, yy, energy, levels=(0.004, 0.02, 0.08, 0.3),
               colors="#a6afb5", linewidths=(0.55, 0.65, 0.7, 0.7))
    ax.axhspan(-0.22, 0.22, color=BLUE, alpha=0.07, zorder=-2)
    ax.axhline(0, color=BLUE, lw=1.65, zorder=4)
    roots = np.arange(-2, 3) * np.pi
    ax.scatter(roots, np.ones_like(roots), s=25, marker="o", facecolor="white",
               edgecolor=RUST, linewidth=1.15, zorder=5)
    ax.text(-1.98 * np.pi, 0.12, text["sheet"], color=BLUE, fontsize=8)
    ax.annotate(text["roots"], xy=(np.pi, 1), xytext=(0.35 * np.pi, 1.34),
                color=RUST, fontsize=8,
                arrowprops={"arrowstyle": "-", "lw": 0.65, "color": RUST})
    ax.set_xlim(x.min(), x.max())
    ax.set_ylim(y.min(), y.max())
    ax.set_xticks((-2 * np.pi, -np.pi, 0, np.pi, 2 * np.pi),
                  (r"$-2\pi$", r"$-\pi$", r"$0$", r"$\pi$", r"$2\pi$"))
    ax.set_yticks((0, 1))
    ax.set_xlabel(text["x"])
    ax.set_ylabel(text["y"])
    ax.set_title(text["geometry"], loc="left", pad=8)
    ax.text(0.02, 0.97, r"$g_a(x)=(1+\frac{1}{4}\tanh x)\sin x$",
            transform=ax.transAxes, ha="left", va="top", fontsize=7.5,
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.9, "pad": 1.5})


def orders(ax: plt.Axes, text: dict[str, str]) -> None:
    eps = np.logspace(-3, -1, 200)
    ax.loglog(eps, eps, color=BLUE, lw=1.7)
    ax.loglog(eps, eps**2, color=RUST, lw=1.7)
    ax.text(1.8e-3, 2.5e-3, text["sheet_order"], color=BLUE, fontsize=8)
    ax.text(2.1e-3, 6e-6, text["root_order"], color=RUST, fontsize=8)
    ax.set_xlim(1e-3, 1e-1)
    ax.set_ylim(1e-6, 2e-1)
    ax.set_xticks((1e-3, 1e-2, 1e-1))
    ax.set_yticks((1e-6, 1e-4, 1e-2))
    ax.set_xlabel(text["noise"])
    ax.set_ylabel(text["guide"])
    ax.set_title(text["orders"], loc="left", pad=8)
    ax.grid(True, which="major", lw=0.45, color="#d4d9dc")
    ax.text(0.03, 0.05, text["order_note"], transform=ax.transAxes,
            fontsize=7, color=GRAY,
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.92, "pad": 1})


def dynamics(ax: plt.Axes, text: dict[str, str]) -> None:
    t = np.linspace(0, 4, 320)
    for u, alpha in ((0.5, 0.62), (1.0, 0.82), (2.0, 1.0)):
        value = flow(t, u)
        ax.plot(t, value, color=BLUE, alpha=alpha, lw=1.55)
        ax.plot(t, -value, color=RUST, alpha=alpha, lw=1.3, ls="--")
        ax.text(0.035, u + 0.07, rf"$u={u:g}$", color=BLUE, fontsize=7.2)
    ax.axhline(0, color="#a6afb5", lw=0.6)
    ax.set_xlim(0, 4)
    ax.set_ylim(-2.2, 2.2)
    ax.set_xticks((0, 1, 2, 3, 4))
    ax.set_yticks((-2, -1, 0, 1, 2))
    ax.set_xlabel(text["time"])
    ax.set_ylabel(r"$\pm\Phi_t(u)$")
    ax.set_title(text["dynamics"], loc="left", pad=8)
    ax.text(0.99, 0.94, text["flow_note"], transform=ax.transAxes,
            ha="right", va="top", fontsize=7.6, color=INK,
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.9, "pad": 1.5})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--language", choices=("en", "zh"), default="en")
    args = parser.parse_args()
    chinese = args.language == "zh"
    if chinese:
        font_path = Path("/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc")
        if not font_path.is_file():
            raise RuntimeError("Noto Sans CJK SC is needed for the Chinese figure")
        font_manager.fontManager.addfont(str(font_path))
        family = font_manager.FontProperties(fname=str(font_path)).get_name()
    else:
        family = "DejaVu Sans"
    plt.rcParams.update({
        "font.family": family, "font.size": 8, "mathtext.fontset": "dejavusans",
        "axes.linewidth": 0.65, "axes.edgecolor": INK,
        "pdf.fonttype": 42, "ps.fonttype": 42,
        "svg.hashsalt": "noise-selected-rectification-qtds-math-figure-v2",
    })
    text = labels(chinese)
    fig = plt.figure(figsize=(7.05, 4.9))
    grid = fig.add_gridspec(2, 2, height_ratios=(1.07, 0.93),
                           left=0.09, right=0.97, bottom=0.11, top=0.93,
                           hspace=0.51, wspace=0.36)
    geometry(fig.add_subplot(grid[0, 0]), text)
    orders(fig.add_subplot(grid[0, 1]), text)
    dynamics(fig.add_subplot(grid[1, :]), text)
    for ax in fig.axes:
        ax.spines[["top", "right"]].set_visible(False)
        ax.tick_params(direction="out", length=2.5, width=0.6, labelsize=7.5)
    stem = "fibre_selection_zh" if chinese else "Fig1"
    metadata = {"Creator": "Noise Selected Rectification mathematical figure builder"}
    fig.savefig(OUTPUT_DIR / f"{stem}.pdf", metadata=metadata)
    fig.savefig(OUTPUT_DIR / f"{stem}.svg", metadata=metadata)
    plt.close(fig)


if __name__ == "__main__":
    main()
