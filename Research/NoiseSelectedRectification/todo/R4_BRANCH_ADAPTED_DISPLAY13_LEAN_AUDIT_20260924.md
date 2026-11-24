# R4 display-(13) Lean-facing adversarial audit

Date: 2026-09-24

Status: **analytic statement independently checked; Lean-facing producer
chain open; no R4 priority, theorem, or submission status changes.**

## Selected earliest unverified display conclusion

The current near-term R4 manuscript is
`manuscript/r4_coalescing_contact/main.tex`.  Its compact transition,
fused-boundary, separated-expansion, and global single-weight theorem already
have conventional evidence and independent/post-integration audits.  The
first later displayed conclusion whose exact scalar kernel has no executable
Lean proof is Theorem `thm:branch-adapted-canonical-law`, display (13):

```text
∫ min(|y|, |y - λ|)^α h_λ(y) dy ≤ D_(m,n,α) H(λ),
h_λ(y) = exp(-y^(2m) (y-λ)^(2n) / 2),
H(λ) = ∫ h_λ.
```

This is the sole new analytic producer for display (14).  The later fixed-
scale Gaussian modules cannot instantiate it: they use a supplied positive
Gaussian scale and `weightedNearestGaussianEnvelope`, while (13) uses the
moving algebraic kernel and Lebesgue scaling at both contacts.

The conventional proof was audited in
`R4_BRANCH_ADAPTED_CANONICAL_LAW_{EVIDENCE,INDEPENDENT_AUDIT,POST_INTEGRATION_AUDIT}_20260915.md`.
Those records support its literal analytic scope; they do not constitute a
Lean verification.

## Source-level dependency audit

| Manuscript step | Exact required producer | Current Lean evidence | Verdict |
| --- | --- | --- | --- |
| Define `h_λ`, its positivity, and pointwise reflection | algebraic identities | `R4BranchAdaptedAlgebraicKernelPrelude20260924.lean`: `h_nonneg`, `h_reflect` | checked |
| Use `λ ↦ -λ` in integrals | Lebesgue measure preservation under `y ↦ -y` plus integrability | `R4BranchAdaptedAlgebraicKernelReflection20260924` | checked |
| Treat `H(λ)` as a finite positive normalizer | `Integrable h`; a positive restriction integral | `integrable_h`; `integral_h_pos` | checked for the literal kernel |
| Compact `|λ|≤2` part | one common integrable contact-moment envelope and a uniform positive lower mass | no R4 declaration | open |
| `λ≥2`, left and right midpoint bounds | pointwise bounds plus two restricted-integral scaling inequalities with their Jacobians | left: registered pointwise atom plus exact `Iic` Lebesgue transport and `L^(n/m)` power identity; right: registered pointwise atom | transformed-majorant inequalities remain open |
| Root-neighbourhood lower terms | measurability and integral lower bounds on the two explicit intervals, plus their disjointness | separately registered left/right restricted mass floors and `R4BranchAdaptedRootWindowsDisjointAtom20260924` | global-normalizer assembly is open |
| Conclude (13) | assemble the preceding bounds into one finite `D` | no R4 declaration | open |
| Use (13) in (14) | Borel/measurable branch weight, integrability of `q h`, and its `rho(0)H/2` lower normalizer | geometry has pointwise selector only | open |

`R4BranchAdaptedCanonicalGeometryAtom.lean` already proves the pointwise
distance/selector facts.  The new prelude proves the only direct pointwise
algebra needed for reflection and imports that geometry.  Its focused check:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedAlgebraicKernelPrelude20260924.lean
```

passes, with only `propext`, `Classical.choice`, and `Quot.sound` in its
printed axiom boundary.  It intentionally proves no integral claim.
Its complete 00→05 atom package is
`R4_BRANCH_ADAPTED_ALGEBRAIC_KERNEL_PRELUDE_{BLUEPRINT,SEMANTIC_AUDIT,EVIDENCE}_20260924.md`;
the module is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean` for the root's later full replay.

## Exact blueprint and proof attempt

For `L≥2`, write `d_L(y)=min(|y|,|y-L|)`.  The manuscript's intended
inequalities are valid on paper:

```text
∫_(y≤L/2) d_L(y)^α h_L(y)dy
 ≤ L^(-n(α+1)/m) ∫ |u|^α exp(-2^(-2n-1)|u|^(2m))du,

∫_(y≥L/2) d_L(y)^α h_L(y)dy
 ≤ L^(-m(α+1)/n) ∫ |u|^α exp(-2^(-2m-1)|u|^(2n))du,

H(L) ≥ 2 exp(-(3/2)^(2n)/2)L^(-n/m)
     + 2 exp(-(3/2)^(2m)/2)L^(-m/n).
```

The scaling powers, contact orders, and factor two have been rechecked.
The two summands are now separately proved as restrictions to the literal
left and right root windows.  No Lean declaration presently combines them
into the displayed global bound for `H(L)`; that assembly remains open.
The proof attempt closes the pointwise reflection and selected-contact
distance, but stops at the first genuinely measure-theoretic premise:

```text
Integrable (fun y => exp (-(y^(2m)*(y-L)^(2n))/2)) volume.
```

This premise is necessary before the manuscript can call `H(L)` a normalizer
or use the global reflection/change-of-variables argument.  It is true, but
is not supplied by either existing R4 Lean family.  Mathlib contains the
one-sided `integrableOn_rpow_mul_exp_neg_rpow` family; the missing project
work is the explicit two-contact tail/compact split, conversion from natural
even powers to `rpow`, and recombination over the three measurable regions.
Thus the former finiteness blockage was an **absent R4 producer**, not a
demonstrated false inequality or a missing hypothesis in the scalar theorem.

The earliest admissible next declaration is therefore:

```text
R4BranchAdaptedAlgebraicKernelIntegrability20260924.integrable_h
  (m n : Nat) (hm : 0 < m) (hn : 0 < n) (l : Real) :
  Integrable (h m n l) volume
```

It is now accompanied by the separate finite-positive-mass atom
`R4BranchAdaptedAlgebraicKernelPositiveMass20260924.integral_h_pos`.  The
compact and large-parameter contact-moment lemmas above remain required
before any wrapper for (13) or (14) is added.  A conditional
relative-normalization wrapper would merely repeat the missing premise and
is not an admissible next step.

The two midpoint pointwise producers are now registered separately. The
right-halfline atom uses the literal R4 reflection to prove
`h m n L y = h n m L (L-y)`, then invokes the left atom with the orders
swapped. Its final bound on `L/2 ≤ y` is
`exp(-((y-L)^(2n)*(L/2)^(2m)/2))`; it remains strictly before any halfline
change of variables or restricted integral.

## Falsification conditions

Reject or narrow the producer if any formal calculation loses a half-line,
uses the zero-root lower scale for the right root, treats pointwise reflection
as an integral identity without measure transport, or derives a probability
law without `Integrable (q*h)` and a positive finite normalizer.  No such
failure was found in the conventional scalar calculation.

## Disposition

R4 remains `priority_unverified`.  Display (13) is analytically audited but
Lean-open; display (14), comparator recovery, journal evidence, and every
submission gate remain open at their recorded scopes.

## 2026-09-24 completion update: literal kernel display-(13) bridge

The preceding disposition is superseded for the formalized literal kernel.
`R4CompactPositiveSeparationUniformRatio20260924` closes `0≤L≤2` (including
zero), `R4LargePositiveSeparationUniformRatio20260924` closes `2≤L`, and
`R4PositiveSeparationUniformRatio20260924` joins those exact cases.  The
registered `R4BranchAdaptedWeightedKernelNegativeReflection20260924` proves
Lebesgue-negation equalities for precisely the weighted numerator and the
normalizer.  Consequently `R4AllSeparationUniformRatio20260924` proves, for
natural `m,n>0`, real `α≥0`, and every real `L`,

```text
∫ twoContactDistance L y ^ α * h m n L y dy
  ≤ max(Ccompact(m,n,α), Clarge(m,n,α)) * H m n L.
```

This is the exact formal literal-kernel form of display (13), with the
coefficient retained as a maximum of named unevaluated finite profile and
compact-envelope constants.  It does not prove any stronger statement about
arbitrary non-natural contact orders, sharpness, display (14), or any
probability/TV/asymptotic/publication consequence.  The registered target
build completed 8,691 jobs; the full trusted check passed and the direct
replay checked 15,001 `VPSP` declarations.
