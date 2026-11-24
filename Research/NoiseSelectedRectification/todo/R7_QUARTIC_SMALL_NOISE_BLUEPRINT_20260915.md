# R7 quartic small-noise branch law blueprint (2026-09-15)

Status: **local theorem chain passed; independent audit pending.** This is a
finite one-dimensional normal-coordinate family.  It neither identifies the
active R7 logarithmic-tail manuscript phase nor claims a global posterior,
total-variation convergence, originality, Q2 classification, or submission
readiness.

## Exact statement

For `n : N`, set `epsilon_n = (n+1)^(-1)`.  On each branch `s in {+,-}`, fix
`a_s>0`, `b_s>0`, and `c_s>=0`, and define the unnormalised branch mass

```text
M_s(n) = a_s integral_R exp(-(b_s u^2+c_s epsilon_n^2 u^4)) du.
P_+(n) = M_+(n)/(M_+(n)+M_-(n)).
```

The target local conclusion is

```text
P_+(n) ->
 a_+ I(b_+) / (a_+ I(b_+) + a_- I(b_-)),
I(b)=integral_R exp(-b u^2) du.
```

## Dependency DAG and kernel evidence

| Node | Exact obligation | Artifact | State |
| --- | --- | --- | --- |
| Q1 | `epsilon_n^2 -> 0` | `R7NonlinearQuarticPhaseSmallNoise.lean` | passed |
| Q2 | pointwise phase convergence | same file | passed |
| Q3 | integrable Gaussian domination for `b>0,c>=0` | same file | passed |
| Q4 | full branch-mass convergence by DCT | same file | passed |
| Q5 | strict positivity of each quadratic Gaussian mass | `R7NonlinearQuarticPhaseSmallNoiseBranches.lean` | passed |
| Q6 | quotient/normalized two-branch limit | same file | passed |
| Q7 | standalone scoped theorem and independent adversarial audit | `R7NonlinearQuarticPhaseSmallNoiseMaster.lean`; `R7_NONLINEAR_QUARTIC_SMALL_NOISE_INDEPENDENT_AUDIT_20260915.md` | passed |
| Q8 | literal retained-cutoff integral/full-minus-tail reassembly | `R7NonlinearQuarticPhaseCutoffReassembly.lean` | passed |
| Q9 | normalized density `L¹` and TV convergence | `R7NonlinearQuarticPhaseTV.lean` | passed |
| Q10 | active-manuscript phase bridge audit | `R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md` | narrowed: mismatch |

The successful Q1--Q6 command is

```sh
lake build Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoiseBranches
lake env lean scripts/NSRTrustedBoundary.lean
```

## Proof skeleton

1. Compute `epsilon_n^2 -> 0`.
2. For each fixed `u`, use continuity of `exp` to obtain convergence of the
   quartic density to `exp(-b*u^2)`.
3. Since `c>=0`, the quartic term only decreases the exponent, so the
   integrable quadratic Gaussian is a common majorant.
4. Apply dominated convergence to each full branch integral.
5. Positivity of the limiting Gaussian masses and `a_s>0` make the limiting
   denominator nonzero.
6. Apply continuity of division to the two convergent branch masses.

## Falsification and retirement conditions

* If `c<0`, the stated Gaussian domination can fail, so this route is
  inapplicable without a replacement coercive majorant.
* If a branch coefficient `a_s` is nonpositive, the object is not the stated
  positive branch probability.
* The exact limit contains `I(b_+)` and `I(b_-)`; it must not be replaced by
  an inverse-determinant law without a separately proved common-factor
  identity.  The scalar original-coordinate Gaussian-tilt calculation is an
  explicit counterexample to that replacement.
* A connection to the R7 manuscript requires an explicit derivation that its
  rescaled phase has this form and that its posterior reduction is exactly
  these two branch masses.  In its absence, this blueprint remains a local
  theorem family only.
