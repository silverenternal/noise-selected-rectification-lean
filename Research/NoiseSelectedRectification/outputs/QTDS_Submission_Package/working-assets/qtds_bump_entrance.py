#!/usr/bin/env python3
"""QT03: limiting shrinking-target entrance atom for two explicit profiles.

Run: python3 qtds_bump_entrance.py
No finite-epsilon simulations or experimentally fitted curves are used.
"""
from pathlib import Path
import csv
import json
import math
import platform

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import erf, ndtr

HERE = Path(__file__).resolve().parent
LO, HI = 0.25, 1.0 / 3.0
CENTRE, HALF = (LO + HI) / 2, (HI - LO) / 2
AMPLITUDE = 10.0
RADIUS = 10.0
BREAKS = (-RADIUS, 0.0, LO, CENTRE, HI, 1.0, RADIUS)


def bump(x):
    z = (x - CENTRE) / HALF
    return math.exp(1.0 - 1.0 / (1.0 - z*z)) if abs(z) < 1 else 0.0


def profile(x, variant):
    return math.sin(math.pi*x) * (1.0 + (AMPLITUDE*bump(x) if variant == 2 else 0.0))


def gaussian(x):
    return math.exp(-0.5*x*x)/math.sqrt(2.0*math.pi)


def integrate_pieces(f, tolerance):
    values, estimates = [], []
    for lo, hi in zip(BREAKS[:-1], BREAKS[1:]):
        value, err = quad(f, lo, hi, epsabs=tolerance, epsrel=tolerance, limit=300)
        values.append(value)
        estimates.append(err)
    return math.fsum(values), math.fsum(estimates)


def calculate(tolerance):
    rows = []
    normals = {}
    estimates = []
    for variant in (1, 2):
        def weighted(x):
            return gaussian(x)/math.sqrt(1.0 + profile(x, variant)**2)
        A, err = integrate_pieces(weighted, tolerance)
        normals[variant] = A
        estimates.append(err)
        for a in np.linspace(0.0, 1.5, 61):
            numerator, err = integrate_pieces(
                lambda x: weighted(x)*erf(float(a)*math.sqrt(1.0 + profile(x, variant)**2)/math.sqrt(2.0)), tolerance)
            rows.append((variant, float(a), numerator/A))
            estimates.append(err)
    return normals, rows, max(estimates)


def main():
    normal_ref, ref, error_ref = calculate(1e-12)
    normal_check, check, error_check = calculate(2e-10)
    shifts = [abs(row[2]-other[2]) for row, other in zip(ref, check)]
    tail_bound = 2*ndtr(-RADIUS)
    with (HERE/'qtds_bump_entrance.csv').open('w', newline='') as out:
        writer = csv.writer(out)
        writer.writerow(['profile', 'threshold_a', 'limiting_P_T_equals_0'])
        writer.writerows((variant, f'{a:.8f}', f'{p:.16g}') for variant, a, p in ref)
    p = np.array([r[2] for r in ref]).reshape(2, -1)
    a = np.array([r[1] for r in ref]).reshape(2, -1)[0]
    # Physical figure width matches the 372 TeX pt article text block.
    # Font sizes thus remain approximately their specified size in the manuscript.
    with plt.rc_context({'font.size': 10, 'axes.labelsize': 10,
                         'xtick.labelsize': 9, 'ytick.labelsize': 9}):
        fig, (ax, ax2) = plt.subplots(2, 1, figsize=(5.15, 6.0),
                                      sharex=True, layout='constrained')
        ax.plot(a, p[0], label=r'$g_1(x)=\sin(\pi x)$', lw=2.0, color='#284b80')
        ax.plot(a, p[1], label=r'$g_2(x)=(1+10\chi(x))g_1(x)$', lw=2.0,
                color='#bf503a', linestyle='--')
        ax.set(ylabel=r'Limiting atom $\mathbb{P}(T_a=0)$', xlim=(0, 1.5), ylim=(0, 1))
        ax.legend(frameon=False, fontsize=10, loc='lower right')
        ax2.plot(a, p[1]-p[0], color='#704080', lw=2.0)
        ax2.axhline(0, color='black', lw=.6)
        ax2.set(xlabel=r'Entrance threshold $a$',
                ylabel=r'$\mathbb{P}(T_a^{(2)}=0)-\mathbb{P}(T_a^{(1)}=0)$',
                xlim=(0, 1.5))
    fig.savefig(HERE/'qtds_bump_entrance.pdf', metadata={'Creator': 'qtds_bump_entrance.py'})
    fig.savefig(HERE/'qtds_bump_entrance.png', dpi=150)
    summary = {
        'profiles': 'g1=sin(pi*x), g2=(1+10*chi)*g1',
        'bump': 'chi=exp(1-1/(1-z*z)) for |z|<1; 0 otherwise; z=(x-7/24)/(1/24)',
        'event': 'T_a=h_a(U), h_a(u)=0 iff |u|<=a; values are the limiting atom, not finite-noise probabilities',
        'formula': 'P(|U|<=a)=E[erf(a*sqrt(1+g(X)^2)/sqrt(2))/sqrt(1+g(X)^2)]/E[(1+g(X)^2)^(-1/2)]',
        'normalizers_reference': {str(k): v for k,v in normal_ref.items()},
        'normalizer_max_refinement_difference': max(abs(normal_ref[k]-normal_check[k]) for k in normal_ref),
        'probability_max_refinement_difference': max(shifts),
        'largest_quad_absolute_error_estimate_reference': error_ref,
        'largest_quad_absolute_error_estimate_check': error_check,
        'gaussian_tail_mass_bound_beyond_R': tail_bound,
        'truncation_note': 'Both normalizer and numerator omitted absolute tail <= gaussian_tail_mass_bound_beyond_R; quad errors are estimates, not certified interval bounds.',
        'threshold_at_0_5': {str(i+1): float(p[i,20]) for i in range(2)},
        'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__, 'matplotlib': matplotlib.__version__,
    }
    (HERE/'qtds_bump_entrance_metadata.json').write_text(json.dumps(summary, indent=2, ensure_ascii=False)+'\n')
    print(json.dumps(summary, indent=2, ensure_ascii=False))

if __name__ == '__main__':
    main()
