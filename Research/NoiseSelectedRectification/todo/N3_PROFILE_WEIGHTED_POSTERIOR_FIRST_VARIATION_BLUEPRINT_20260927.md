# Profile-class weighted posterior first variation (2026-09-27)

**Current status (2026-09-27): proved at the exact observable scope below.**
The original candidate and its atomic proof obligations are retained as the
blueprint. `N3ProfileWeightedPhysicalTwoTerm20260927.lean` closes the genuine
full-plane weighted numerator and posterior first correction for bounded
continuous tests with a bounded continuous normal derivative trace and a
global normal Lipschitz bound. The same file proves a tangential
bounded-continuous specialization. See
`todo/N3_PROFILE_WEIGHTED_PHYSICAL_FIRST_VARIATION_EVIDENCE_20260927.md`.

For a fixed bounded test `f(s,h)` with a bounded continuous normal derivative
near `h=0`, write the real posterior numerator as the Gaussian-prior
integral of `f` times the original profile likelihood. The actual physical
sheet/root-box/cemetery partition must be used in both numerator and evidence.
The existing evidence theorem gives `E(ε)=L ε+A ε²+o(ε²)`, `L>0`.

On the physical sheet, set `h=εu`. The fixed-s rescaled kernel has
`K₀(s,u)=exp(-s²/2) exp[-u²(1+g(s)²)/2]` and first variation `u³K₀`.
Taylor expansion of the test gives

`f(s,εu)=f(s,0)+εu ∂₂f(s,0)+o(ε)`.

Thus the putative weighted sheet `ε²` coefficient is the integral of
`K₀(s,u)[u³ f(s,0)+u ∂₂f(s,0)]`. **Both summands are odd in u**, so the
coefficient should be zero. A proof needs an integrated DCT bound for the
*weighted difference quotient*, including the moving window
`|εu|<1/2`; a formal oddness calculation alone does not prove the
`o(ε²)` remainder.

Each root box should contribute `ε² a_i f(root_i,1)+o(ε²)`, with a common
summable Gaussian-lattice majorant `‖f‖∞ B_i`; the cemetery term is bounded
by `‖f‖∞` times the existing exponentially small mass. Then the weighted
numerator has `ε N_f+ε² B_f+o(ε²)` and posterior expectation satisfies

`E_ε[f]=N_f/L+ε(B_f/L-A N_f/L²)+o(ε)`.

Here `N_f` is the **unnormalized** sheet first coefficient and `B_f` the
**unnormalized** root-box second coefficient, both with the same Gaussian
prior normalization as `L,A`. This formula is now proved under the stated
test-function hypotheses; a generic selected-allocation version remains open.

Minimum proof atoms:

1. Lean: integral of both formal sheet first-variation summands is zero for
   bounded measurable tangent traces `f₀(s), f₁(s)`.
2. Lean: weighted sheet difference-quotient DCT from bounded `f`, bounded
   normal difference quotient, and pointwise derivative at zero.
3. Lean: fixed-root weighted COV limit and countable Tannery with the
   *same* physical root boxes; cemetery bound.
4. Lean: posterior ratio expansion, with the true evidence and numerator.

The surviving boundary is insufficient uniform normal regularity of `f`:
plain bounded continuity does not control the order-ε weighted sheet
remainder. The proved theorem uses a bounded continuous normal derivative
trace and a global normal Lipschitz bound. The tangential specialization
has zero normal difference and therefore needs only bounded continuity.
