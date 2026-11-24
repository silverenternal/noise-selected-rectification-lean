#!/usr/bin/env python3
"""Finite-grid QT12 check: direct two-dimensional iterates versus the ODE flow.

This is neither a proof nor a check of the random initial measure.  The script
writes only results.csv next to itself. Python standard library only.
"""
import csv
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EPSILONS = (0.1, 0.05, 0.025, 0.0125)
THETAS = (-2.0, 0.0, 2.0)
INITIAL_NORMALS = (-1.2, -0.5, 0.0, 0.5, 1.2)
INITIAL_FIBRES = (-1000.0, 0.0, 3.2)
T = 1.0


def g(x):
    """Bounded smooth admissible periodic profile, with g(0) != 0."""
    return math.sin(math.pi * (x - 0.2))


def step(x, y, lam):
    # Direct map: do not use the expanded two-step recurrence from the proof.
    return y * g(x), y * (y - 1.0 - lam)


def phi(t, u, theta):
    if theta == 0.0:
        return u / math.sqrt(1.0 + 2.0*t*u*u)
    return u*math.exp(theta*t) / math.sqrt(1.0 + (u*u/theta)*math.expm1(2.0*theta*t))


def vec_error(x, y, eps, sign, scalar):
    """Infinity norm vs sign * (-g(0),1) * scalar."""
    return max(abs(x/eps - sign*(-g(0))*scalar), abs(y/eps - sign*scalar))


def evaluate(theta, eps):
    lam = theta*eps*eps
    dt = 2.0*eps*eps
    last = int(math.floor(T/dt + 1e-12))
    maxima = dict(even_base=0.0, odd_base=0.0, even_fibre=0.0,
                  odd_fibre=0.0, even_alignment=0.0, odd_alignment=0.0,
                  even_midpoint_vector=0.0, odd_midpoint_vector=0.0)
    for u in INITIAL_NORMALS:
        for x0 in INITIAL_FIBRES:
            x, y = step(x0, eps*u, lam)
            x, y = step(x, y, lam)  # even path begins at F^2
            for j in range(last + 1):
                t = j*dt
                v = phi(t, u, theta)
                ox, oy = step(x, y, lam)  # odd path begins at F^3
                maxima['even_base'] = max(maxima['even_base'], abs(y/eps-v))
                maxima['odd_base'] = max(maxima['odd_base'], abs(oy/eps+v))
                maxima['even_fibre'] = max(maxima['even_fibre'], abs(x/eps+g(0)*v))
                maxima['odd_fibre'] = max(maxima['odd_fibre'], abs(ox/eps-g(0)*v))
                maxima['even_alignment'] = max(maxima['even_alignment'], abs((x+g(0)*y)/eps))
                maxima['odd_alignment'] = max(maxima['odd_alignment'], abs((ox+g(0)*oy)/eps))
                nx, ny = step(ox, oy, lam)  # next even mesh point
                if j < last:
                    nox, noy = step(nx, ny, lam)
                    mid = phi(t+dt/2.0, u, theta)
                    maxima['even_midpoint_vector'] = max(maxima['even_midpoint_vector'],
                        vec_error((x+nx)/2.0, (y+ny)/2.0, eps, 1.0, mid))
                    maxima['odd_midpoint_vector'] = max(maxima['odd_midpoint_vector'],
                        vec_error((ox+nox)/2.0, (oy+noy)/2.0, eps, -1.0, mid))
                x, y = nx, ny
    return maxima


def main():
    fields = ('theta', 'epsilon', 'even_base', 'odd_base', 'even_fibre',
              'odd_fibre', 'even_alignment', 'odd_alignment',
              'even_midpoint_vector', 'odd_midpoint_vector')
    rows = []
    for theta in THETAS:
        for eps in EPSILONS:
            vals = evaluate(theta, eps)
            if not all(math.isfinite(v) for v in vals.values()):
                raise ValueError('Nonfinite error encountered')
            rows.append({'theta': f'{theta:.1f}', 'epsilon': f'{eps:.4f}',
                         **{k: f'{v:.12g}' for k, v in vals.items()}})
    with (ROOT/'results.csv').open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print('theta={theta:>4} eps={epsilon:>6} even_base={even_base:>14} '
              'odd_base={odd_base:>14} even_fibre={even_fibre:>14} '
              'odd_fibre={odd_fibre:>14}'.format(**row))


if __name__ == '__main__':
    main()
