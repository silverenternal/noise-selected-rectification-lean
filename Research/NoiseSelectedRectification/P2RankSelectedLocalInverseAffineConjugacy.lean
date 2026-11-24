import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local-inverse transport under a supplied affine coordinate conjugacy

The rank-selected NSR-S coordinates at two roots live in distinct dependent
range/kernel subtype products.  This file isolates the analytic part of their
transport.  Once a continuous-linear equivalence between those coordinate
products and the corresponding local coordinate conjugacy have been supplied,
the strict inverse-function API gives the local-inverse conjugacy.

The construction of that dependent coordinate equivalence is intentionally
outside this module.  In particular, this theorem does not identify the
periodic isolated-root coordinates by definitional equality.
-/

namespace VPSP.P2RankSelectedLocalInverseAffineConjugacy

open Filter Topology

noncomputable section

variable {E A B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A supplied linear coordinate conjugacy transports the strict local inverse.

`T` is the linear part of an affine source transport after the source origins
have been absorbed into the coordinate maps.  The hypothesis is deliberately
germ-local: global equality is neither needed nor claimed. -/
theorem localInverse_congr_of_coordinateConjugacy
    (g0 : E → A) (g1 : E → B)
    (x : E)
    (d0 : E ≃L[ℝ] A) (d1 : E ≃L[ℝ] B)
    (T : E ≃L[ℝ] E) (Q : A ≃L[ℝ] B)
    (h0 : HasStrictFDerivAt g0 d0.toContinuousLinearMap x)
    (h1 : HasStrictFDerivAt g1 d1.toContinuousLinearMap (T x))
    (hcoordinate : ∀ᶠ z in 𝓝 x, g1 (T z) = Q (g0 z)) :
    ∀ᶠ q in 𝓝 (g0 x),
      T (h0.localInverse g0 d0 x q) =
        h1.localInverse g1 d1 (T x) (Q q) := by
  let candidate : B → E := fun y =>
    T (h0.localInverse g0 d0 x (Q.symm y))
  have hTinv_tendsto : Tendsto T.symm (𝓝 (T x)) (𝓝 x) := by
    convert T.symm.continuous.continuousAt.tendsto using 1 <;> simp only [T.symm_apply_apply]
  have hconj_at_target : ∀ᶠ w in 𝓝 (T x),
      g1 w = Q (g0 (T.symm w)) := by
    have h := hTinv_tendsto.eventually hcoordinate
    filter_upwards [h] with w hw
    simpa using hw
  have hinverse0_at_target : ∀ᶠ w in 𝓝 (T x),
      h0.localInverse g0 d0 x (g0 (T.symm w)) = T.symm w := by
    exact hTinv_tendsto.eventually h0.eventually_left_inverse
  have hleft : ∀ᶠ w in 𝓝 (T x), candidate (g1 w) = w := by
    filter_upwards [hconj_at_target, hinverse0_at_target] with w hw hInv
    rw [show candidate (g1 w) =
      T (h0.localInverse g0 d0 x (Q.symm (g1 w))) by rfl, hw,
      Q.symm_apply_apply, hInv, T.apply_symm_apply]
  have hunique : ∀ᶠ y in 𝓝 (g1 (T x)),
      candidate y = h1.localInverse g1 d1 (T x) y :=
    h1.localInverse_unique hleft
  have hQ_tendsto : Tendsto Q (𝓝 (g0 x)) (𝓝 (g1 (T x))) := by
    rw [show g1 (T x) = Q (g0 x) by
      exact hcoordinate.self_of_nhds]
    exact Q.continuous.continuousAt.tendsto
  have h := hQ_tendsto.eventually hunique
  filter_upwards [h] with q hq
  simpa [candidate, Function.comp_apply] using hq

/-- The same transport theorem in the form used by rank-selected local
coordinates: the two coordinate types may be arbitrary normed spaces.  The
caller supplies the derivative-range/kernel transport `Q`; its construction
is the remaining geometric task in the periodic witness. -/
theorem rankSelectedLocalInverse_congr_of_affineConjugacy
    (coordinate0 : E → A) (coordinate1 : E → B)
    (x : E)
    (derivative0 : E ≃L[ℝ] A) (derivative1 : E ≃L[ℝ] B)
    (T : E ≃L[ℝ] E) (Q : A ≃L[ℝ] B)
    (hcoordinate0 : HasStrictFDerivAt coordinate0
      derivative0.toContinuousLinearMap x)
    (hcoordinate1 : HasStrictFDerivAt coordinate1
      derivative1.toContinuousLinearMap (T x))
    (hconjugacy : ∀ᶠ z in 𝓝 x, coordinate1 (T z) = Q (coordinate0 z)) :
    ∀ᶠ q in 𝓝 (coordinate0 x),
      T (hcoordinate0.localInverse coordinate0 derivative0 x q) =
        hcoordinate1.localInverse coordinate1 derivative1 (T x) (Q q) :=
  localInverse_congr_of_coordinateConjugacy coordinate0 coordinate1 x
    derivative0 derivative1 T Q hcoordinate0 hcoordinate1 hconjugacy

end
end VPSP.P2RankSelectedLocalInverseAffineConjugacy

#print axioms VPSP.P2RankSelectedLocalInverseAffineConjugacy.localInverse_congr_of_coordinateConjugacy
#print axioms VPSP.P2RankSelectedLocalInverseAffineConjugacy.rankSelectedLocalInverse_congr_of_affineConjugacy
