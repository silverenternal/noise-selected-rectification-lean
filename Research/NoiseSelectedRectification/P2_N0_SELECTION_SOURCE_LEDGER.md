# N0 measurable Taylor-certificate selection: source and hypothesis ledger

## Exact bottleneck

For the NSR-S residual `R = F - y_0`, the derived Taylor certificates form
the correspondence

\[
 C(x)=\{(r,K):0<r\le1,\ K\ge0,\
 \|R(z)-R(x)-DR(x)(z-x)\|\le K\|z-x\|^2
 \text{ for all }z\in B(x,r)\}.
\]

An arbitrary classical choice from `C(x)` is not known to be measurable.
This is not a Lean inconvenience: a nonmeasurable selection cannot be put
under the claimed intrinsic Hausdorff integral.

## Technique considered

The Kuratowski--Ryll-Nardzewski measurable-selection theorem applies to a
weakly measurable correspondence into a Polish space with nonempty closed
values. The raw `C(x)` is unsuitable as written: `r>0` and the strict open
ball make it neither visibly closed-valued nor immediately weakly
measurable. The correct candidate route is a compact truncation on closed
balls together with a rational radius shrink after selection.

The other possible route is a Borel/analytic-graph theorem. That route must
state its exact conclusion (often universal rather than Borel
measurability); it must not be substituted for KRN by name alone.

## Sources consulted

- K. Kuratowski and C. Ryll-Nardzewski, *A general theorem on selectors*,
  Bull. Acad. Polon. Sci. Ser. Sci. Math. Astronom. Phys. **13** (1965),
  397–403. Target hypothesis: weak measurability and nonempty closed values
  in a Polish range.
- C. Castaing and M. Valadier, *Convex Analysis and Measurable
  Multifunctions*, Lecture Notes in Mathematics 580, Springer, 1977.
  Used only as a formulation/graph-measurability cross-check, not as a claim
  that the present correspondence already satisfies its hypotheses.

## Acceptance test before use

No theorem declaration may state a measurable NSR-S Taylor radius until it
contains named proofs of: (i) nonempty compact truncated values, (ii) the
chosen measurable-selection hypothesis, (iii) selector membership, and
(iv) strict-window recovery by a fixed shrink. Any failure leaves N0 open.
