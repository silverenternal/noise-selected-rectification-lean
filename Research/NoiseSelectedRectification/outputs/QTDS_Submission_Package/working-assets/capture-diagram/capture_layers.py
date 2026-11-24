#!/usr/bin/env python3
"""Render and check a finite window of the scalar capture classification."""

from __future__ import annotations

import csv
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent


def p(y: float) -> float:
    return y * (y - 1.0)


def iterate(y: float, n: int) -> float:
    for _ in range(n):
        y = p(y)
    return y


def main() -> None:
    roots = [1.0]
    for _ in range(6):
        roots.append((1.0 + math.sqrt(1.0 + 4.0 * roots[-1])) / 2.0)

    # Check the defining recurrence and first scalar hit for both reflected
    # families.  The zero endpoint is the one duplicate, with hitting time 0.
    for j, root in enumerate(roots):
        assert 1.0 <= root < 2.0
        if j:
            assert abs(p(root) - roots[j - 1]) < 2e-15
        for y in ([root] if j == 0 else [root, 1.0 - root]):
            for k in range(j + 1):
                assert abs(iterate(y, k)) > 1e-8
            assert abs(iterate(y, j + 1)) < 2e-13
    assert 1.0 - roots[0] == 0.0

    # Midpoint checks exercise both sides and the central interval. They are
    # a numerical diagnostic, not a replacement for the proposition's proof.
    segments = [
        (1.0 - roots[2], 1.0 - roots[1], +1),
        (1.0 - roots[1], 0.0, -1),
        (0.0, 1.0, +1),
        (1.0, roots[1], -1),
        (roots[1], roots[2], +1),
    ]
    for lo, hi, sign in segments:
        y = (lo + hi) / 2.0
        assert math.copysign(1.0, iterate(y, 40)) == sign

    with (OUT / "capture_layers.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["j", "r_j", "one_minus_r_j", "positive_first_hit", "reflected_first_hit"])
        for j, root in enumerate(roots):
            writer.writerow([j, f"{root:.15g}", f"{1-root:.15g}", j + 1, 0 if j == 0 else j + 1])

    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 9,
        "pdf.fonttype": 42, "ps.fonttype": 42,
        "svg.hashsalt": "qtds-scalar-capture-20261124",
    })
    fig, ax = plt.subplots(figsize=(5.15, 2.55))
    fig.subplots_adjust(left=.065, right=.98, top=.94, bottom=.34)
    ax.set_xlim(-1.11, 2.11)
    ax.set_ylim(-.85, 1.2)
    ax.axis("off")

    # These are projections of the two y-strips, not root boxes or posterior
    # contours. The width is illustrative and satisfies 0 < delta < 1/2.
    delta = .18
    assert 0.0 < delta < .5
    ax.axvspan(-delta, delta, facecolor="#6aa968", alpha=.15, zorder=-3)
    ax.axvspan(1-delta, 1+delta, facecolor="#9b83c0", alpha=.17, zorder=-3)
    ax.text(0, 1.04, r"$T_0$", ha="center", va="center", fontsize=9)
    ax.text(1, 1.04, r"$T_1$", ha="center", va="center", fontsize=9)

    # A gray dotted segment indicates unshown infinitely many intervals; it
    # is intentionally not assigned a sign.
    ax.plot([-1, 1-roots[2]], [0, 0], color="0.58", lw=3, ls=":")
    ax.plot([roots[2], 2], [0, 0], color="0.58", lw=3, ls=":")
    colors = {+1: "#136b8a", -1: "#b34e1f"}
    for lo, hi, sign in segments:
        ax.plot([lo, hi], [0, 0], lw=5, solid_capstyle="butt", color=colors[sign])
        ax.text((lo + hi)/2, .16, "$+$" if sign > 0 else "$-$",
                ha="center", va="center", weight="bold", fontsize=12,
                color=colors[sign])

    # Filled circles are capture points; the two open circles are the
    # basin endpoints and are not classified as interior capture points.
    values = [1-roots[2], 1-roots[1], 0.0, 1.0, roots[1], roots[2]]
    ax.scatter(values, [0]*len(values), marker="o", s=24, color="black", zorder=4)
    ax.scatter([-1, 2], [0, 0], marker="o", s=34, facecolor="white", edgecolor="0.3", zorder=5)
    ax.text(-1, -.14, "$-1$", ha="center", va="top")
    ax.text(2, -.14, "$2$", ha="center", va="top")
    labels = [
        (1-roots[2], r"$1-r_2$", "$k=3$", .71),
        (1-roots[1], r"$1-r_1$", "$k=2$", .44),
        (0., "$0$", "$k=0$", .44),
        (1., "$r_0=1$", "$k=1$", .44),
        (roots[1], r"$r_1$", "$k=2$", .44),
        (roots[2], r"$r_2$", "$k=3$", .71),
    ]
    for y, label, hit, height in labels:
        ax.plot([y, y], [.04, height-.08], color="0.35", lw=.65)
        ax.text(y, height, label, ha="center", va="center", fontsize=9)
        ax.text(y, -.29, hit, ha="center", va="top", fontsize=8.5)

    ax.text(.5, -.60, r"Initial base coordinate $y_0$", ha="center", va="center")
    fig.text(.5, .16,
             r"$+$/$-$: eventual even-iterate sign on open intervals; $\bullet$: first hit of $0$ at $k$",
             ha="center", va="center", fontsize=8.5)
    fig.text(.5, .09, r"$\circ$: excluded basin endpoints; dots: omitted layers",
             ha="center", va="center", fontsize=8.5)
    fig.text(.5, .025, r"Shading: scalar strip projections, $\delta=0.18$; not root boxes or posterior contours",
             ha="center", va="center", fontsize=8.5)
    fig.savefig(OUT / "capture_layers.pdf", metadata={"Creator": "QTDS scalar capture diagram"})
    fig.savefig(OUT / "capture_layers.svg", metadata={"Creator": "QTDS scalar capture diagram"})
    fig.savefig(OUT / "capture_layers.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
