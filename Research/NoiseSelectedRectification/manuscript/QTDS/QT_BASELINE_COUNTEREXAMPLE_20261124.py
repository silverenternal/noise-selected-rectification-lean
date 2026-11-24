#!/usr/bin/env python3
"""Finite-grid diagnostics for QTDS baseline dynamics; not a proof.

Run from any directory with Python 3. Records unconditioned deterministic
orbits on a bounded profile; it does not sample the selected initial law.
"""
import json
import math


def g(x):
    return 0.2 + 0.6 * math.sin(math.pi * x)


def step(x, y):
    return y * g(x), y * (y - 1.0)


def basin_probe(y0):
    x, y = 0.37, y0
    for n in range(100000):
        if abs(y) < 0.01:
            return {"initial": y0, "observation": "entered |y|<0.01", "n": n}
        if abs(y) > 3.0:
            return {"initial": y0, "observation": "entered |y|>3", "n": n}
        if y == 2.0:
            return {"initial": y0, "observation": "base fixed at 2", "n": n}
        x, y = step(x, y)
    return {"initial": y0, "observation": "unclassified in finite run", "n": n}


def scaled_probe(eps, u):
    # Both N values satisfy N eps^2 -> infinity along this grid.
    n0 = round(eps ** -3)
    n_even = n0 + (n0 % 2)
    n_odd = n_even + 1
    h = eps ** 1.5
    x, y = 0.37, eps * u
    entrance = None
    observed = {}
    for n in range(n_odd + 1):
        if entrance is None and abs(y) <= h:
            entrance = n
        if n in (n_even, n_odd):
            expected_y = math.copysign(1.0 / math.sqrt(2.0), u) * (1 if n % 2 == 0 else -1)
            target = (-g(0.0) * expected_y, expected_y)
            observed["even" if n % 2 == 0 else "odd"] = {
                "n": n,
                "n_eps2": n * eps * eps,
                "vector_error": math.hypot(math.sqrt(n) * x - target[0], math.sqrt(n) * y - target[1]),
                "base_sign": 1 if y > 0 else -1,
            }
        x, y = step(x, y)
    if entrance is None:
        raise RuntimeError("finite diagnostic window did not contain entrance")
    return {"eps": eps, "u": u, "h_over_eps": h / eps, "h2T": h * h * entrance, **observed}


def main():
    cases = [-2.0, -1.0001, -1.0, -0.9999, 0.0, 0.5, 1.0, 1.5, 1.9999, 2.0, 2.0001]
    print(json.dumps({
        "scope": "finite deterministic stress test; no posterior or universal convergence claim",
        "profile": "g(x)=0.2+0.6 sin(pi x), x0=0.37",
        "basin": [basin_probe(y) for y in cases],
        "scaled": [scaled_probe(eps, u) for eps in (0.1, 0.05, 0.025, 0.0125) for u in (-2.0, -0.4, 0.4, 2.0)],
    }, indent=2))


if __name__ == "__main__":
    main()
