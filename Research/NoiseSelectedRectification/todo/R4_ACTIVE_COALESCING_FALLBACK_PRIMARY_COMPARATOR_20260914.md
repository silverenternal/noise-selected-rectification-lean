# R4 active coalescing fallback: primary theorem comparators

Status: **primary theorem pages checked where stated; direct inclusion remains
unverified.** This is a fallback-specific source record for the scalar R4
family. It records theorem hypotheses and conclusions, including retrieval
failures. It makes no novelty, firstness, priority-clearance, or submission
claim.

## Exact fallback tested

For integers `m,n >= 1`, a bounded continuous `rho : R -> [0,infty)` with
`rho(0)>0`, and `eps>0`, put

```text
r_tau(x) = x^m (x-tau)^n,
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m)(x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)),
lambda = tau/delta.
```

The active scalar package has four comparison targets:

| Target | Exact conclusion tested |
| --- | --- |
| T1 | `E(eps,delta*lambda)/delta -> rho(0) H_(m,n)(lambda)` uniformly for `lambda` in every compact set, where `H_(m,n)(lambda)=integral exp(-y^(2m)(y-lambda)^(2n)/2) dy`. |
| T2 | Under `x=delta*y`, the normalized real laws converge to the normalized `H` profile in total variation, compact-uniformly in `lambda`. |
| M1 | `H_(m,n)(lambda)=C_m lambda^(-n/m)+C_n lambda^(-m/n)+o(lambda^(-n/m)+lambda^(-m/n))` as `lambda -> +infinity`. |
| T3 | Along every `eps->0`, `tau->0+`, `tau/delta->infinity`, the original-variable evidence has the two local-width terms `rho(0) C_m eps^(1/m)tau^(-n/m)` and `rho(tau) C_n eps^(1/n)tau^(-m/n)` plus little-o of their sum. |

At every fixed `tau>0`, the phase

```text
f_tau(x) = x^(2m)(x-tau)^(2n)/2
```

has stationary orders `2m-1` at `0` and `2n-1` at `tau`. Thus the separated
contacts are already degenerate when `m>1` or `n>1`; at `tau=0` they fuse to
an order `2(m+n)-1` stationary point. This fact controls each direct
hypothesis comparison below.

## Closest recovered primary theorems

### Bleistein (1968): uniform coalescence, but simple separated saddles

R. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby
Stationary Points and Algebraic Singularities*, **Indiana University
Mathematics Journal** 17 (1968), 533--559, DOI
`10.1512/iumj.1968.17.17033`.

* Primary scan read: `http://www.iumj.indiana.edu/IUMJ/FTDLOAD/1968/17/17033/pdf`.
  SHA-256 of the inspected 27-page scan:
  `137003d9e0ecf48dbc517fb6c92f9430bf54cbced76374d0ff95d8e1dca592ef`.
* Exact locators: printed p. 533, (1.1); pp. 534--536, (2.1)--(2.3);
  pp. 539--541, (2.28) and (2.35); pp. 541--543, Section 3; pp. 555--558,
  Appendix I.

The theorem-level construction starts with an analytic contour integral
`I(k;alpha)=integral g(t) exp(k f(t;alpha)) dt` and requires in (2.3) that,
when the parameters are distinct, **all stationary points are simple**. For
an `s`-fold coalescence, the merged point has order `s`; an assumed global
one-to-one analytic change of variables reduces the phase to a canonical
polynomial form. Equation (2.28) gives the resulting expansion and (2.35)
states its uniform remainder control. Section 3 permits algebraic branch
points, zeroes, and poles in the amplitude.

Comparison:

| Checked feature | Exact result | R4 consequence |
| --- | --- | --- |
| Uniformity while stationary points coalesce | Yes, through the canonical analytic-contour construction and remainder `(2.35)`. | Uniform coalescing-critical-point methodology is established prior art. |
| Permanently degenerate separated R4 contacts | No: `(2.3)` requires simple separated stationary points. | For general `m>1` or `n>1`, the stated theorem is inapplicable. Amplitude singularities in Section 3 do not move the R4 powers from phase to amplitude. |
| `m=n=1` | The local multiplicity obstruction disappears. | Inclusion is still unverified: the required contour, analyticity, and global transformation assumptions have not been instantiated for the positive real R4 integral. |
| T1/M1/T3 | No theorem page checked states R4's monomial profile, scaling, or every-path separated-coalescing expansion. | Not directly supplied. |
| T2 | No normalized positive real law or total-variation conclusion. | Not supplied. |

### Bennett--Howls--Nemes--Olde Daalhuis (2018): arbitrary-order saddles,
fixed phase

T. Bennett, C. J. Howls, G. Nemes, and A. B. Olde Daalhuis, *Globally Exact
Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM Journal on
Mathematical Analysis** 50 (2018), 2144--2177, DOI `10.1137/17M1154217`.

* Primary repository PDF read: `https://kar.kent.ac.uk/68713/1/M115421.pdf`.
  SHA-256 of the inspected copy:
  `4120efd9c2254d252c5fef408437f6bd0a82e528f8f70c648c398c8b57750064`.
* Exact locators: printed pp. 2147--2150, Section 2 and equations (1)--(12);
  printed pp. 2162--2163, Section 6 and equation (45); printed p. 2169,
  Section 9.

For `I^(n)(z;alpha_n)=integral_(P^(n)) exp(-z f(t))g(t)dt`, Section 2
defines a saddle of order `omega_j-1` by vanishing derivatives through that
order and a nonzero `omega_j` derivative; `omega_j>2` is explicitly
degenerate. The stated setup has analytic phase and amplitude, a convergent
steepest-descent path, and a finite nonempty set of adjacent saddles.
Equations (9)--(12) give the expansion about an arbitrary-order saddle and
an exact remainder expressed through integrals at adjacent saddles, which
may themselves have arbitrary orders. Section 6 gives a Pearcey-cusp example
where two of three saddles coalesce.

Comparison:

| Checked feature | Exact result | R4 consequence |
| --- | --- | --- |
| Arbitrary finite stationary orders | Yes, explicitly in the theorem setup and exact remainder. | Fixed-phase degenerate saddle analysis is prior methodology. |
| R4 fixed `tau>0` local orders | Formally `omega_0=2m`, `omega_tau=2n`. | With a strengthened analytic, suitably decaying amplitude and separately verified contour sectors, this is a close local comparator. It is not a proof for bounded-continuous `rho` on all of `R`. |
| Moving separation `tau=eps^(1/(m+n))*lambda` | The checked result fixes `f` while `z->infinity`. | No compact-uniform moving-`tau` theorem was recovered. |
| T1/M1/T3 | No R4 scaling or two-root real matching statement occurs on the checked theorem pages. | Not directly supplied. |
| T2 | Object is an unnormalized complex contour integral. | No normalized real total-variation law. |

### Berglund--Gentz (2010): parameter-uniform nonquadratic crossover,
different functional

N. Berglund and B. Gentz, *The Eyring--Kramers law for potentials with
nonquadratic saddles*, **Markov Processes and Related Fields** 16 (2010),
549--598, HAL `hal-00294931v2`, arXiv `0807.1681`.

* Primary PDF read: `https://hal.science/hal-00294931/document`.
  SHA-256 of the inspected 43-page copy:
  `a3ba16faa7e94dacd0789d3e32031cc40bec9b4f88db679f3d6fc34cfdead61a`.
* Exact locators: printed pp. 13--25; Theorem 3.2; Theorems 4.2 and 4.4 on
  pp. 20--24; equations (3.10)--(3.19) and (4.2)--(4.23).

Theorem 3.2 assumes a `C^5` potential with a quartic nonquadratic-saddle
normal form and a unique gate between two open valleys, and proves a sharp
capacity asymptotic with a multiplicative remainder tending to one. Remark
3.4 records the even `2p` flat-direction extension. Under a
parameter-dependent `C^5` symmetric pitchfork normal form, Theorem 4.2 gives
a capacity formula with explicit Bessel crossover functions, uniformly
bounded on the nonnegative parameter axis; its crossover parameter is
`lambda_2/(2 epsilon C_4)^(1/2)`. Theorem 4.4 gives the longitudinal
pitchfork counterpart with two gates in series.

Comparison:

| Checked feature | Exact result | R4 consequence |
| --- | --- | --- |
| Parameter-uniform nonquadratic crossover | Yes, in Theorems 4.2 and 4.4. | Such small-noise crossover analysis is established prior methodology. |
| Two nearby critical objects | Yes, via pitchfork-created saddles and their capacity effects. | Multiple-object matching has direct precedent. |
| R4 `m=n=1` critical numerical scale | Both have an `epsilon^(1/2)` scale. | Equal power alone does not instantiate the source: normal form and functional differ. |
| General R4 `(m,n)` and scale `epsilon^(1/(m+n))` | No checked theorem states the two-root monomial model. | Not directly supplied. |
| T1--T3 and T2 | Capacities/mean first-passage quantities, not static evidence or normalized density laws. | No evidence, TV, or R4 matching conclusion follows. |

## Retrieval boundary

The primary texts above were successfully recovered and checked at the
listed locators. The remaining direct search target is a theorem for a
**parameter-varying positive real Laplace integral with two already-degenerate
minima whose separation can vanish**, ideally with a normalized-law metric or
an immediately applicable normalization argument.

Searches documented in
`R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md` found
additional title/metadata leads but did not recover a theorem page satisfying
that joint description. In particular, no theorem text was recovered there
that both retains permanent degeneracy before coalescence and is uniform in
the separation parameter. This is a retrieval failure, not evidence that no
such theorem exists.

For the normalized-law axis, the checked Schillings--Sprungk--Wacker (2020)
and Helin--Kretschmann (2022) primary theorems have unique,
positive-definite-minimum hypotheses, which fail for R4. They establish that
normalized-law Laplace approximation is prior methodology, but they do not
resolve the missing degenerate/multiple-minimum comparator.

## Disposition

The closest checked primary results cover the three individual ingredients:
uniform coalescence (Bleistein), permanent arbitrary degeneracy (Bennett et
al.), and parameter-uniform nonquadratic crossover (Berglund--Gentz). None
of their checked theorem statements directly contains the full R4 package
T1--T3 under its bounded-continuous-prior, positive-real, moving-separation
hypotheses. That non-inclusion is only a theorem-scope fact. The correct
status of the R4 fallback remains `priority_unverified`.
