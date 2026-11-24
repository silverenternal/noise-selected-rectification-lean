# QT12 parameter-window direct-orbit numerical cross-check

2026-11-24. This is a **finite deterministic sanity check**, not a proof,
certified numerical bound, independent human mathematical review, or author
approval. In particular it does not sample or verify the whole-plane random
initial law, the moving-likelihood comparison, convergence in distribution,
or a uniform bound over any continuous parameter set.

`direct_orbit_check.py` independently iterates the original two-dimensional map
`F_g,lambda(x,y)=(y*g(x),y*(y-1-lambda))`, without using the proof's expanded
two-step recurrence. We use `g(x)=sin(pi*(x-0.2))`, a bounded smooth periodic
profile with separated simple zeros and **nonzero** `g(0)`. Thus the fibre
alignment is nontrivial. For each fixed `theta=-2,0,2`, `lambda=theta*epsilon²`,
`epsilon=0.1,0.05,0.025,0.0125`, `u=-1.2,-0.5,0,0.5,1.2`, and initial
fibre coordinate `x0=-1000,0,3.2`, set `y0=epsilon*u` and iterate from
`(x0,y0)`.

On each mesh point `t_j=2*j*epsilon² <= 1` we compare the vectors
`F^(2j+2)/epsilon` and `F^(2j+3)/epsilon` to `b_g Phi(t_j,u)` and
`-b_g Phi(t_j,u)` respectively, where `b_g=(-g(0),1)` and `Phi` is the
closed-form solution stated in the candidate theorem. At each mesh interval
fully within `[0,1]`, we also compare the linear interpolation at its midpoint
with the flow there. The two-step fibre burn-in, signs, and physical time
factor follow the theorem's exact indexing. The CSV contains separate maxima
over all selected `u`, `x0`, and tested times for even/odd base errors,
even/odd fibre errors, the alignment quantity `abs((x_n+g(0)*y_n)/epsilon)`,
and midpoint vector infinity-norm errors. These are not suprema over the
continuous interval or over all possible inputs.

The largest tested component error across the even and odd mesh-point paths
for each parameter is:

| θ | ε=0.1 | ε=0.05 | ε=0.025 | ε=0.0125 |
| ---: | ---: | ---: | ---: | ---: |
| −2 | 0.285764 | 0.130035 | 0.0599242 | 0.0284859 |
| 0 | 0.273264 | 0.124702 | 0.0583569 | 0.0280683 |
| 2 | 0.328920 | 0.148046 | 0.0675780 | 0.0319328 |

The tested errors decrease along this particular grid, and midpoint and
alignment values are recorded independently in `results.csv`. This observation
cannot establish an asymptotic rate, uniform convergence, or correctness
outside the tested cases. There is no predetermined acceptance threshold.
Floating-point roundoff and the ODE closed-form evaluation are not enclosed
by interval arithmetic; the calculation uses that closed-form formula as its
comparison oracle.

## Reproduce

Run in a **copy** of this directory, since the script overwrites `results.csv`:

```sh
python3 direct_orbit_check.py
```

The script uses only Python's standard library. On this host, Python 3.14.10,
a temporary-directory rerun generated an identical CSV byte for byte; such
byte identity is not guaranteed across Python/OS implementations.

- The checked `parameter-window-review.tex` SHA-256:
  `db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27`.
- `direct_orbit_check.py` SHA-256:
  `659b5fe6a6bbab634d2b7af16eebee0972692844c157b128b80d7836cd000c37`.
- `results.csv` SHA-256:
  `97d91cbed0f46599e57cb0189dfd75bb3730b64c59e08b92f1e7e4e7061295ba`.

The parameter-window result remains a working candidate, subject to the H+6
scope decision and actual independent mathematical review. The numerical exercise does not alter the manuscript or establish task approval; a copy is provided in the internal review ZIP.
