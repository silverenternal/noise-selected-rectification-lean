#!/usr/bin/env python3
"""Deterministic direct-coordinate quadrature for the periodic-profile paper.

The full evidence and physical root-box event are integrated from their
original (s,y) Gaussian-prior integrands.  The partition points only help the
quadrature resolve narrow peaks; no asymptotic/local-kernel formula is used in
the finite-epsilon integrals.  This is a numerical sanity check, not proof.
"""
from __future__ import annotations

import csv
import json
import math
import platform
import sys
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path

import numpy as np
import scipy
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad

ROOT = Path(__file__).resolve().parent
EPSILONS = [0.00625, 0.003125, 0.0015625]
ORDERS = [48, 64, 96]
S_CUT = 10.0
Y_CUT = 8.0
ROOT_LABELS = range(-9, 10)
GAUSS_NORM = 1.0 / (2.0 * math.pi)


def profile(name: str, s: np.ndarray | float):
    h = np.sin(np.pi * s)
    if name == "sine":
        return h
    if name == "sine_plus_sine_cubed":
        return h + h**3
    raise ValueError(name)


def intervals_from_points(points: list[float]) -> list[tuple[float, float]]:
    pts = sorted(set(float(x) for x in points))
    return [(a, b) for a, b in zip(pts[:-1], pts[1:]) if b > a]


@lru_cache(maxsize=None)
def legendre_rule(a: float, b: float, order: int):
    x, w = leggauss(order)
    return (0.5 * (b - a) * x + 0.5 * (a + b), 0.5 * (b - a) * w)


def integrate_rectangles(func, x_intervals, y_intervals, order: int) -> float:
    total = 0.0
    for xa, xb in x_intervals:
        xs, wx = legendre_rule(xa, xb, order)
        for ya, yb in y_intervals:
            ys, wy = legendre_rule(ya, yb, order)
            xx = xs[:, None]
            yy = ys[None, :]
            vals = func(xx, yy)
            total += float(wx @ (vals @ wy))
    return total


def direct_kernel(name: str, eps: float):
    def kernel(s, y):
        gs = profile(name, s)
        energy = y**2 * (gs**2 + (y - 1.0) ** 2)
        return GAUSS_NORM * np.exp(-0.5 * (s**2 + y**2) - energy / (2.0 * eps**2))
    return kernel


def full_domain_intervals(eps: float):
    sp = [-S_CUT, S_CUT]
    for n in ROOT_LABELS:
        sp.extend([n - 8.0 * eps, float(n), n + 8.0 * eps])
    yp = [-Y_CUT, -8.0 * eps, 0.0, 8.0 * eps, 0.5,
          1.0 - 8.0 * eps, 1.0, 1.0 + 8.0 * eps, 1.5, Y_CUT]
    sp = [x for x in sp if -S_CUT <= x <= S_CUT]
    yp = [y for y in yp if -Y_CUT <= y <= Y_CUT]
    return intervals_from_points(sp), intervals_from_points(yp)


def root_box_intervals(eps: float, n: int):
    dx = min(8.0 * eps, 0.24)
    sx = intervals_from_points([n - 0.25, n - dx, float(n), n + dx, n + 0.25])
    yp = [0.5, 1.0 - 8.0 * eps, 1.0, 1.0 + 8.0 * eps, 1.5]
    yp = [max(0.5, min(1.5, y)) for y in yp]
    sy = intervals_from_points(yp)
    return sx, sy


def direct_root_union(name: str, eps: float, order: int) -> float:
    kernel = direct_kernel(name, eps)
    total = 0.0
    for n in ROOT_LABELS:
        sx, sy = root_box_intervals(eps, n)
        total += integrate_rectangles(kernel, sx, sy, order)
    return total


def coefficient_L(name: str) -> tuple[float, float]:
    def integrand(s: float) -> float:
        gs = float(profile(name, s))
        return math.exp(-0.5 * s * s) / math.sqrt(1.0 + gs * gs) / math.sqrt(2.0 * math.pi)
    val, err = quad(integrand, -10.0, 10.0, epsabs=2e-14, epsrel=2e-14, limit=500)
    return val, err


def coefficient_A() -> float:
    return sum(math.exp(-0.5 * (n * n + 1.0)) / math.pi for n in range(-15, 16))


def main():
    # Preregistered 1% prototype: run the hardest/smallest-noise sine case
    # first at orders 64 and 96. Do not continue to the full sweep if the
    # finite-epsilon integrals are unstable under this refinement.
    proto_eps = 0.0015625
    proto_kernel = direct_kernel("sine", proto_eps)
    proto_sx, proto_sy = full_domain_intervals(proto_eps)
    proto = []
    for order in (64, 96):
        proto.append({
            "order": order,
            "evidence": integrate_rectangles(proto_kernel, proto_sx, proto_sy, order),
            "root_mass": direct_root_union("sine", proto_eps, order),
        })
    proto_e_change = abs(proto[1]["evidence"] - proto[0]["evidence"]) / abs(proto[1]["evidence"])
    proto_r_change = abs(proto[1]["root_mass"] - proto[0]["root_mass"]) / abs(proto[1]["root_mass"])
    if max(proto_e_change, proto_r_change) > 0.01:
        raise RuntimeError("1% prototype failed: 64-to-96 refinement exceeds 1%; stop before full sweep")

    A = coefficient_A()
    out = {
        "prototype_preflight": {
            "profile": "sine",
            "epsilon": proto_eps,
            "orders": proto,
            "relative_change_evidence_64_to_96": proto_e_change,
            "relative_change_root_mass_64_to_96": proto_r_change,
            "passed_1pct_stability_gate": True,
        },
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "python": sys.version,
        "platform": platform.platform(),
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "command": "python3 numerical_check.py",
        "method": "tensor Gauss-Legendre quadrature on direct original (s,y) integrands, split at known narrow-peak neighborhoods",
        "truncation": {"s": [-S_CUT, S_CUT], "y": [-Y_CUT, Y_CUT], "root_labels": [-9, 9],
                       "full_evidence_omitted_prior_mass_upper_bound": math.erfc(S_CUT / math.sqrt(2.0)) + math.erfc(Y_CUT / math.sqrt(2.0)),
                       "root_union_omitted_prior_mass_upper_bound": math.erfc((9.0 + 0.75) / math.sqrt(2.0))},
        "epsilons": EPSILONS,
        "orders": ORDERS,
        "A": A,
        "profiles": {},
    }
    for name in ("sine", "sine_plus_sine_cubed"):
        L, L_err = coefficient_L(name)
        rows = []
        for eps in EPSILONS:
            order_values = []
            for order in ORDERS:
                kernel = direct_kernel(name, eps)
                sx, sy = full_domain_intervals(eps)
                evidence = integrate_rectangles(kernel, sx, sy, order)
                root_mass = direct_root_union(name, eps, order)
                order_values.append({"order": order, "evidence": evidence, "root_mass": root_mass,
                                    "evidence_second_scaled": (evidence - L * eps) / eps**2,
                                    "root_mass_scaled": root_mass / eps**2,
                                    "rare_posterior_scaled": root_mass / evidence,
                                    "rare_posterior_over_eps": root_mass / evidence / eps})
            fine = order_values[-1]
            prev = order_values[-2]
            rows.append({
                "epsilon": eps,
                "orders": order_values,
                "refinement_relative_change_evidence": abs(fine["evidence"] - prev["evidence"]) / abs(fine["evidence"]),
                "refinement_relative_change_root_mass": abs(fine["root_mass"] - prev["root_mass"]) / abs(fine["root_mass"]),
                "predicted_A": A,
                "predicted_A_over_L": A / L,
                "relative_error_second_scaled": abs(fine["evidence_second_scaled"] - A) / A,
                "relative_error_rare_scaled": abs(fine["rare_posterior_over_eps"] - A / L) / (A / L),
            })
        out["profiles"][name] = {"L": L, "L_quad_error_estimate": L_err, "A": A, "rows": rows}
    path = ROOT / "results.json"
    path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    csv_path = ROOT / "results.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        fields = ["profile", "epsilon", "L", "A", "A_over_L", "evidence",
                  "evidence_second_scaled", "root_mass", "root_mass_scaled",
                  "rare_posterior_over_epsilon", "relative_error_second_scaled",
                  "relative_error_rare_scaled", "refinement_relative_change_evidence",
                  "refinement_relative_change_root_mass"]
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for profile_name, pdata in out["profiles"].items():
            for row in pdata["rows"]:
                fine = row["orders"][-1]
                writer.writerow({"profile": profile_name, "epsilon": row["epsilon"],
                    "L": pdata["L"], "A": pdata["A"], "A_over_L": row["predicted_A_over_L"],
                    "evidence": fine["evidence"],
                    "evidence_second_scaled": fine["evidence_second_scaled"],
                    "root_mass": fine["root_mass"], "root_mass_scaled": fine["root_mass_scaled"],
                    "rare_posterior_over_epsilon": fine["rare_posterior_over_eps"],
                    "relative_error_second_scaled": row["relative_error_second_scaled"],
                    "relative_error_rare_scaled": row["relative_error_rare_scaled"],
                    "refinement_relative_change_evidence": row["refinement_relative_change_evidence"],
                    "refinement_relative_change_root_mass": row["refinement_relative_change_root_mass"]})
    print(json.dumps(out, indent=2))
    print(f"\nWrote {path} and {csv_path}")


if __name__ == "__main__":
    main()
