"""Build the proof-oriented fibre-selection schematic used in the manuscript.

The figure is deliberately non-numerical.  It visualizes only statements proved
in the paper: the geometry of the zero fibre and the normal integration scales
that distinguish the sheet from isolated root cells.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib import font_manager
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle


OUTPUT_DIR = Path(__file__).resolve().parent
PDF_OUTPUT = OUTPUT_DIR / "fibre_selection.pdf"
SVG_OUTPUT = OUTPUT_DIR / "fibre_selection.svg"


def _arrow(ax: plt.Axes, start: tuple[float, float], end: tuple[float, float]) -> None:
    ax.add_patch(
        FancyArrowPatch(
            start,
            end,
            arrowstyle="-|>",
            mutation_scale=10,
            linewidth=1.1,
            color="0.1",
            shrinkA=0.0,
            shrinkB=0.0,
        )
    )


def _panel_geometry(ax: plt.Axes, *, chinese: bool) -> None:
    rho = 0.30
    roots = (-3.15, 0.0, 3.15)

    ax.add_patch(Rectangle((-4.65, -0.50), 9.3, 1.0, facecolor="0.94", edgecolor="none", zorder=0))
    ax.plot((-4.65, 4.65), (0.0, 0.0), color="0.05", linewidth=2.0, zorder=3)
    ax.text(-4.48, -0.34, r"$T=\{|y|\leq 1/2\}$", fontsize=10, va="center")
    ax.text(1.35, 0.14, r"$S=\mathbb{R}\times\{0\}$", fontsize=10, va="bottom")

    for root in roots:
        ax.add_patch(
            Rectangle(
                (root - rho, 1.0 - rho),
                2.0 * rho,
                2.0 * rho,
                facecolor="none",
                edgecolor="0.30",
                linewidth=1.0,
                linestyle=(0, (3, 2)),
                zorder=2,
            )
        )
        ax.add_patch(Circle((root, 1.0), 0.055, facecolor="0.05", edgecolor="0.05", zorder=4))

    ax.text(-0.12, 1.43, r"$I_z$", fontsize=10, ha="right", va="bottom")
    _arrow(ax, (-0.18, 1.38), (-0.04, 1.28))
    ax.text(3.42, 1.04, r"$(z,1)$", fontsize=10, va="center")
    ax.text(-4.45, 1.68, r"$F_g^{-1}(0)=S\ \cup\ \{(z,1):z\in Z_g\}$", fontsize=10, va="center")
    exterior_label = (
        r"在 $T\cup\bigcup_{z\in Z_g}I_z$ 外：$|F_g|^2\geq e_\rho$"
        if chinese
        else r"outside $T\cup\bigcup_{z\in Z_g}I_z$:  $|F_g|^2\geq e_\rho$"
    )
    ax.text(-4.45, 2.02, exterior_label, fontsize=9, va="center")

    ax.set_xlim(-4.8, 4.8)
    ax.set_ylim(-0.72, 2.25)
    ax.set_xlabel(r"$x$", labelpad=1)
    ax.set_ylabel(r"$y$", rotation=0, labelpad=8)
    ax.set_xticks(roots, [r"$z_{-1}$", r"$z_0$", r"$z_1$"])
    ax.set_yticks((0, 1), (r"$0$", r"$1$"))
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(direction="out", length=3, width=0.8)
    ax.set_title("(a) 纤维与物理区域分配" if chinese else "(a) Fibre and physical allocation", loc="left", fontsize=11, pad=7)


def _panel_scales(ax: plt.Axes, *, chinese: bool) -> None:
    ax.set_xlim(0.0, 10.0)
    ax.set_ylim(-0.38, 3.95)
    ax.axis("off")

    # Sheet: one normal direction contributes one factor of epsilon.
    ax.plot((0.55, 4.15), (3.12, 3.12), color="0.05", linewidth=2.0)
    ax.add_patch(Rectangle((0.55, 2.94), 3.6, 0.36, facecolor="0.70", edgecolor="none", alpha=0.70))
    _arrow(ax, (4.45, 2.94), (4.45, 3.30))
    _arrow(ax, (4.45, 3.30), (4.45, 2.94))
    ax.text(4.62, 3.12, r"法向宽度 $\asymp\varepsilon$" if chinese else r"normal width $\asymp\varepsilon$", fontsize=9, va="center")
    ax.text(0.55, 3.64, r"分支管 $T$：一个法向积分" if chinese else r"sheet tube $T$: one normal integral", fontsize=10, va="center")
    ax.text(0.55, 2.48, r"未归一化质量 $\asymp\varepsilon$" if chinese else r"unnormalized mass $\asymp\varepsilon$", fontsize=10, va="center")

    # Root cell: two normal directions contribute two factors of epsilon.
    ax.add_patch(Rectangle((1.85, 0.70), 1.25, 1.25, facecolor="0.70", edgecolor="0.15", linewidth=1.0))
    ax.add_patch(Circle((2.475, 1.325), 0.050, facecolor="0.05", edgecolor="0.05"))
    _arrow(ax, (1.85, 0.48), (3.10, 0.48))
    _arrow(ax, (3.10, 0.48), (1.85, 0.48))
    _arrow(ax, (3.42, 0.70), (3.42, 1.95))
    _arrow(ax, (3.42, 1.95), (3.42, 0.70))
    ax.text(2.475, 0.23, r"$\asymp\varepsilon$", fontsize=9, ha="center")
    ax.text(3.62, 1.325, r"$\asymp\varepsilon$", fontsize=9, va="center")
    ax.text(0.55, 2.12, r"根单元 $I_z$：两个法向积分" if chinese else r"root cell $I_z$: two normal integrals", fontsize=10, va="center")
    ax.text(0.55, -0.25, r"每个单元的未归一化质量 $O(\varepsilon^2)$" if chinese else r"unnormalized mass of each cell $O(\varepsilon^2)$", fontsize=10, va="bottom")

    # The visual consequence, stated as an asymptotic conclusion rather than data.
    ax.add_patch(Rectangle((6.42, 0.69), 3.00, 2.60, facecolor="none", edgecolor="0.25", linewidth=1.0))
    ax.text(7.92, 2.72, "归一化后" if chinese else "after normalization", fontsize=10, ha="center")
    ax.text(7.92, 2.14, r"分支：$O(1)$" if chinese else r"sheet: $O(1)$", fontsize=10, ha="center")
    ax.text(7.92, 1.55, r"根单元：$O(\varepsilon)$" if chinese else r"root cells: $O(\varepsilon)$", fontsize=10, ha="center")
    ax.text(7.92, 0.96, r"物理补集：$O(e^{-e_\rho/(2\varepsilon^2)}/\varepsilon)$" if chinese else r"exterior: $O(e^{-e_\rho/(2\varepsilon^2)}/\varepsilon)$", fontsize=9, ha="center")
    ax.text(7.92, 0.32, r"后验选择 $S$" if chinese else r"posterior selects $S$", fontsize=11, ha="center", weight="bold")
    _arrow(ax, (5.42, 2.02), (6.25, 2.02))
    ax.set_title("(b) 法向积分尺度" if chinese else "(b) Normal integration scales", loc="left", fontsize=11, pad=7)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--language", choices=("en", "zh"), default="en")
    args = parser.parse_args()
    chinese = args.language == "zh"
    suffix = "_zh" if chinese else ""
    pdf_output = OUTPUT_DIR / f"fibre_selection{suffix}.pdf"
    svg_output = OUTPUT_DIR / f"fibre_selection{suffix}.svg"
    chinese_font = "/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc"
    if chinese:
        if not Path(chinese_font).is_file():
            raise RuntimeError(
                "The Chinese figure requires Noto Sans CJK SC. Install a Noto CJK font package "
                "or update the font path in this script."
            )
        font_manager.fontManager.addfont(chinese_font)
        font_family = font_manager.FontProperties(fname=chinese_font).get_name()
    else:
        font_family = "DejaVu Sans"
    plt.rcParams.update(
        {
            "font.family": font_family,
            "font.size": 10,
            "mathtext.fontset": "dejavusans",
            "axes.linewidth": 0.8,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "svg.hashsalt": "noise-selected-rectification-fibre-selection",
        }
    )
    figure, axes = plt.subplots(1, 2, figsize=(11.2, 4.1), gridspec_kw={"width_ratios": (1.0, 1.18)})
    _panel_geometry(axes[0], chinese=chinese)
    _panel_scales(axes[1], chinese=chinese)
    figure.subplots_adjust(left=0.06, right=0.99, bottom=0.16, top=0.89, wspace=0.28)
    metadata = {"Creator": "Noise Selected Rectification figure builder", "Date": None}
    figure.savefig(pdf_output, bbox_inches="tight", pad_inches=0.02, metadata=metadata)
    figure.savefig(svg_output, bbox_inches="tight", pad_inches=0.02, metadata=metadata)


if __name__ == "__main__":
    main()
