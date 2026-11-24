# R4 direct degenerate-coalescence comparator

Status: **primary theorem text recovered; `priority_unverified`.**  This
record tests a fixed-separation real-Laplace specialization of an
arbitrary-order-saddle theorem, and separately records a recovered real
probability/saddle source.  It does not support an originality, firstness, or
submission claim.

## R4 package tested

For positive integers `m,n`, bounded continuous `rho : R -> [0,infty)` with
`rho(0)>0`, and

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)), lambda = tau/delta,
```

the comparison keys are:

| Key | R4 conclusion |
| --- | --- |
| T1 | At `tau=delta lambda`, a compact-`lambda` uniform evidence profile. |
| T2 | Compact-`lambda` total-variation convergence of the normalized scaled real laws. |
| M1 | The explicit two-root `lambda -> +infinity` profile matching. |
| T3 | The two-term original-variable expansion along every `tau/delta -> +infinity` path. |

For a fixed `tau>0`, set

```text
f_tau(t) = t^(2m)(t-tau)^(2n)/2.
```

Then `0` and `tau` are stationary points of orders `2m-1` and `2n-1`.
Thus they remain degenerate whenever `m>1` or `n>1`, before any coalescence.
The interval between them contains an additional stationary point, a positive
local maximum of `f_tau`; it is exponentially suppressed for the real
Laplace integral but prevents treating the unsplit real line as one local
steepest-descent branch.

## Recovered theorem-level source: arbitrary-order saddle theorem

T. Bennett, C. J. Howls, G. Nemes, and A. B. Olde Daalhuis, *Globally Exact
Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM Journal on
Mathematical Analysis** 50 (2018), 2144--2177, DOI
[`10.1137/17M1154217`](https://doi.org/10.1137/17M1154217), is the recovered
direct theorem-level comparator.

* Repository PDF: `https://kar.kent.ac.uk/68713/1/M115421.pdf`.
* Downloaded PDF SHA-256:
  `4120efd9c2254d252c5fef408437f6bd0a82e528f8f70c648c398c8b57750064`.
* The inspected 35-page copy is `/tmp/r4_bennett3.pdf`; extracted theorem
  text is `/tmp/r4_bennett.txt`.
* Read locators: printed pp. 2147--2150, Section 2 and equations (1)--(12);
  printed pp. 2162--2163, Section 6 and equation (45); printed p. 2169,
  Section 9.

On printed p. 2147, the source defines a critical point of order
`omega_j-1` by vanishing derivatives through order `omega_j-1` and a nonzero
`omega_j` derivative.  It explicitly calls `omega_j>2` a degenerate saddle.
Its object (1) is

```text
I^(n)(z; alpha_n) = integral_(P^(n)) exp(-z f(t)) g(t) dt,
|z| -> infinity,
```

where `P^(n)` is a steepest-descent path from a specified saddle.  The stated
hypotheses require analytic `f` and `g`, convergence on the relevant contour,
and a finite nonempty set of adjacent saddles.  Equations (9)--(12), printed
p. 2150, give an asymptotic expansion about an order-`omega_n-1` saddle and
an **exact remainder** that is a sum of integrals based at its adjacent
saddles, which can themselves have arbitrary orders.  The source calls (12)
a main result.  Its Section 6 further works at a Pearcey cusp where two of
three saddles coalesce; the checked example has a simple saddle and a doubly
degenerate saddle (printed pp. 2162--2163).

This is stronger evidence than a title or abstract: it is a read primary
theorem/result for finite sets of arbitrary-order, possibly degenerate saddle
points, plus an explicit coalesced-saddle example.

### Fixed-`tau` real-Laplace relevance and boundary

The Bennett theorem is formulated on complex steepest contours.  For
comparison, strengthen R4 to an analytic amplitude `rho` with sufficient
decay.  On each outward real ray from `0` or `tau`, `f_tau` is real and
increases away from the corresponding zero, so that ray has the required
steepest-descent direction for `exp(-z f_tau)` with `z=eps^(-2)>0`.  At the
contacts the source orders are

```text
omega_0 = 2m,       omega_tau = 2n.
```

This verifies direct fixed-phase relevance for each permanently degenerate
contact and for adjacent arbitrary-order saddles.  It does **not** make the
full R4 real integral an immediate instance: the branches entering the
interval `(0,tau)` end at its intervening critical point, while the source
uses contours reaching a valley at infinity.  A fixed-`tau` real-Laplace
expansion can instead be assembled by separate local analysis near the two
roots and an exterior positive-gap bound.  The theorem remains a rigorous
prior-art boundary for the arbitrary-order local machinery, rather than a
claimed direct proof of that assembly.

The source is also unavailable under R4's actual amplitude hypothesis of
bounded continuity because it requires analyticity.  Neither its fixed-phase
construction nor a separate fixed-`tau` local assembly makes any estimate
uniform as `tau -> 0`; the relevant geometry, phase gaps, and constants depend
on `tau`.

## Recovered real probability comparator and its boundary

S. O. Rice, *Uniform Asymptotic Expansions for Saddle Point Integrals --
Application to a Probability Distribution Occurring in Noise Theory*, **Bell
System Technical Journal** 47 (1968), 1971--2013, DOI
[`10.1002/j.1538-7305.1968.tb01099.x`](https://doi.org/10.1002/j.1538-7305.1968.tb01099.x),
was also recovered in full from the Internet Archive scan
`https://archive.org/details/bstj47-9-1971`.

* PDF: `https://archive.org/download/bstj47-9-1971/bstj47-9-1971.pdf`.
* Downloaded 44-page PDF SHA-256:
  `14d4a13897220e3182b4ac9d0684e0061cdc165faba0343afb2fdd193998270e`.
* OCR text: `https://archive.org/download/bstj47-9-1971/bstj47-9-1971_djvu.txt`;
  the inspected local copy is `/tmp/r4_rice.txt`.
* Read locators: printed pp. 1971--1975, Sections I--IV; pp. 1993--1995,
  Appendix A; pp. 2002--2005, Appendix E; pp. 1990--1993, Section X.

Rice's problem is a complex saddle integral with a positive large parameter
and an application to a noncentral chi-square probability distribution.  It
states that its uniform expansions apply as a saddle approaches a singularity
or another saddle (p. 1973).  Appendix E gives its two-saddle Airy standard
form (111)--(123) and its coalescing limit.  But Section IV, p. 1975,
explicitly takes the zeros `v_r` of `F'(v)` to be **simple** for the
interpolation construction.  The coalescing two-saddle form has
`F'(v)=v^2-v_1^2` (Appendix E, p. 2002), hence two simple saddles at every
nonzero separation.  Its probability application is a distribution-function
expansion, not a normalized-density total-variation theorem.

Rice therefore proves that uniform multi-saddle analysis connected to a
probability application is established prior methodology.  Its checked
separated-contact hypothesis excludes the general R4 case with permanent
orders `2m-1` and `2n-1` greater than one.

## T1/T2/M1/T3 comparison

| Feature | Bennett et al. (read theorem and fixed-`tau` real-sector relevance) | Rice (read theorem-level development) | Decision |
| --- | --- | --- | --- |
| Permanently degenerate separated contacts | Yes for a fixed analytic phase: arbitrary finite saddle orders and adjacent degenerate saddles are explicit. | No: the standard construction assumes simple separated saddles. | Fixed-phase permanent degeneracy is prior theory; it cannot be advertised as an R4 invention. |
| Coalesced/multiple saddles | Section 6 treats a coalesced Pearcey configuration, but no compact family-uniform theorem was read. | Appendix E gives a two-simple-saddle Airy coalescence expansion. | Uniform coalescence methodology is prior theory. |
| T1 critical scaling and compact-`lambda` evidence law | No varying `tau`, no `tau=eps^(1/(m+n))*lambda`, and no compact-parameter theorem. | Different Airy standard form; no R4 scaling. | **Not directly included.** |
| T2 normalized positive law in TV | Unnormalised contour asymptotics only. | Distribution-function approximation, not normalized-law TV. | **Not included.** |
| M1 explicit two-root constants | No checked `lambda -> infinity` two-root real matching formula. | No R4 two-degenerate-root matching formula. | **Not directly included.** |
| T3 every separated-coalescing path | Fixed phase only; no uniform control as roots approach. | No R4 original-variable every-path theorem. | **Not included.** |
| R4 amplitude and domain | Analytic amplitude and steepest-contour hypotheses; fixed `tau` specialization needs an analytic decaying `rho`. | Analytic complex-integral setting. | Neither theorem directly instantiates bounded-continuous `rho` on the whole real line. |

## Audit disposition

The recovered sources give two concrete prior-art boundaries:

1. arbitrary-order, finite multi-saddle asymptotics with exact remainders
   already exist for a fixed analytic phase, including the local
   real-Laplace saddle sectors relevant to permanently degenerate contacts;
2. parameter-uniform coalescing-saddle methods with a probability application
   already exist for simple separated saddles.

They do not settle whether a previous theorem subsumes the joint R4
bounded-continuous real-Laplace package T1--T3.  That is a scope gap, not
evidence of absence.  R4 remains `priority_unverified`.

Further priority work must recover a theorem whose stated hypotheses cover a
**varying** positive real-Laplace family with two or more already-degenerate
minima, and then compare its parameter range, regularity, normalization
metric, and separated-root regime directly with T1--T3.
