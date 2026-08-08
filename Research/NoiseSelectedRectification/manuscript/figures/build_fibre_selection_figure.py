"""Build the mathematical fibre-geometry figure used in the manuscript.

The figure uses the explicit admissible nonperiodic profile from Proposition 1
and the exact residual energy.  It is an explanatory plot of the model, not
numerical evidence for the theorem.
"""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.patches import Rectangle


OUTPUT_DIR = Path(__file__).resolve().parent
PDF_OUTPUT = OUTPUT_DIR / "fibre_selection.pdf"
SVG_OUTPUT = OUTPUT_DIR / "fibre_selection.svg"


def _profile(x: np.ndarray) -> np.ndarray:
    return (1.0 + 0.25 * np.tanh(x)) * np.sin(x)


def _panel_profile(ax: plt.Axes, *, chinese: bool) -> None:
    x = np.linspace(-3.2 * np.pi, 3.2 * np.pi, 1600)
    roots = np.arange(-3, 4) * np.pi
    ax.plot(x, _profile(x), color="0.08", linewidth=1.45)
    ax.axhline(0.0, color="0.45", linewidth=0.75)
    ax.scatter(roots, np.zeros_like(roots), color="0.08", s=11, zorder=3)
    ax.set_xlim(x.min(), x.max())
    ax.set_ylim(-1.35, 1.35)
    ax.set_xticks((-3 * np.pi, -2 * np.pi, -np.pi, 0.0, np.pi, 2 * np.pi, 3 * np.pi))
    ax.set_xticklabels((r"$-3\pi$", r"$-2\pi$", r"$-\pi$", r"$0$", r"$\pi$", r"$2\pi$", r"$3\pi$"))
    ax.set_yticks((-1, 0, 1))
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$g_a(x)$", rotation=0, labelpad=15)
    ax.text(-8.9, 1.05, r"$g_a(x)=(1+\frac{1}{4}\tanh x)\sin x$", fontsize=9.5)
    ax.text(1.55, -1.12, r"$Z_{g_a}=\pi\mathbb{Z}$", fontsize=9.5)
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(direction="out", length=3, width=0.8)
    title = "(a) 一个非周期可容许剖面函数" if chinese else "(a) A nonperiodic admissible profile"
    ax.set_title(title, loc="left", fontsize=10.5, pad=7)


def _panel_energy(ax: plt.Axes, *, chinese: bool) -> None:
    rho = 0.34
    x = np.linspace(-2.35 * np.pi, 2.35 * np.pi, 700)
    y = np.linspace(-0.55, 1.55, 320)
    x_grid, y_grid = np.meshgrid(x, y)
    g_value = _profile(x_grid)
    energy = y_grid**2 * (g_value**2 + (y_grid - 1.0) ** 2)
    levels = (0.005, 0.02, 0.08, 0.32, 0.80)
    ax.contour(x_grid, y_grid, energy, levels=levels, colors="0.53", linewidths=0.75)
    ax.axhspan(-0.5, 0.5, color="0.94", zorder=-2)
    ax.hlines((-0.5, 0.5), x.min(), x.max(), colors="0.67", linewidth=0.7, linestyles=(0, (2, 2)))
    ax.plot((x.min(), x.max()), (0.0, 0.0), color="0.02", linewidth=1.7, zorder=4)
    roots = np.arange(-2, 3) * np.pi
    for root in roots:
        ax.add_patch(
            Rectangle(
                (root - rho, 1.0 - rho),
                2.0 * rho,
                2.0 * rho,
                facecolor="none",
                edgecolor="0.20",
                linewidth=0.8,
                linestyle=(0, (3, 2)),
                zorder=5,
            )
        )
    ax.scatter(roots, np.ones_like(roots), color="0.02", s=12, zorder=6)
    ax.text(-7.05, -0.29, r"$T=\{|y|\leq 1/2\}$", fontsize=9.5)
    ax.text(3.45, 0.13, r"$S=\mathbb{R}\times\{0\}$", fontsize=9.5)
    ax.text(0.30, 1.43, r"$I_z$", fontsize=9.5)
    energy_label = r"$|F_{g_a}(x,y)|^2$ 等高线" if chinese else r"$|F_{g_a}(x,y)|^2$ contours"
    ax.text(-7.05, 1.41, energy_label, fontsize=9.5)
    ax.set_xlim(x.min(), x.max())
    ax.set_ylim(y.min(), y.max())
    ax.set_xticks((-2 * np.pi, -np.pi, 0.0, np.pi, 2 * np.pi))
    ax.set_xticklabels((r"$-2\pi$", r"$-\pi$", r"$0$", r"$\pi$", r"$2\pi$"))
    ax.set_yticks((-0.5, 0, 0.5, 1.0, 1.5))
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$y$", rotation=0, labelpad=8)
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(direction="out", length=3, width=0.8)
    title = "(b) 精确残差能量与零纤维" if chinese else "(b) Exact residual energy and the zero fibre"
    ax.set_title(title, loc="left", fontsize=10.5, pad=7)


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
    figure, axes = plt.subplots(1, 2, figsize=(10.7, 3.55), gridspec_kw={"width_ratios": (1.0, 1.0)})
    _panel_profile(axes[0], chinese=chinese)
    _panel_energy(axes[1], chinese=chinese)
    figure.subplots_adjust(left=0.07, right=0.99, bottom=0.18, top=0.87, wspace=0.22)
    metadata = {"Creator": "Noise Selected Rectification figure builder", "Date": None}
    figure.savefig(pdf_output, bbox_inches="tight", pad_inches=0.02, metadata=metadata)
    figure.savefig(svg_output, bbox_inches="tight", pad_inches=0.02, metadata=metadata)


if __name__ == "__main__":
    main()
