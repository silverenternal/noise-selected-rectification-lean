import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility

/-!
# Derived normal lower scale for NSR-S

The NSR-S geometry must not receive a smallest normal scale as an atlas
parameter.  This file defines a conservative positive scale directly from the
inverse of the derivative-derived rank-selected normal equivalence.  The
extra `1` makes the definition total at zero-rank points; on every active
normal direction it is still a genuine lower bound for the true derivative.

This is only the normal-scale leg of the F-side geometry.  It does not yet
define a C² remainder or a physical reach/window.
-/

namespace VPSP.P2NSRSDerivedNormalScale

open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- A total lower normal scale derived from the actual inverse normal
derivative.  It is deliberately conservative: `1 / (1 + ||A⁻¹||)` is
positive even in the zero-rank case and is bounded by the true least singular
scale on every active normal direction. -/
def derivedNormalLowerScale
    {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : ℝ :=
  (1 + ‖(rankSelectedNormalRestrictionEquiv data.forward x).symm.toContinuousLinearMap‖)⁻¹

theorem derivedNormalLowerScale_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    0 < derivedNormalLowerScale data x := by
  unfold derivedNormalLowerScale
  positivity

/-- The derived scale is a true lower operator bound for the rank-selected
normal derivative.  No basis, singular-value list, or auxiliary normal scale
is supplied by the caller. -/
theorem derivedNormalLowerScale_mul_norm_le_rankSelectedNormalRestriction
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d)
    (u : submersionNormalSpace data.forward x) :
    derivedNormalLowerScale data x * ‖u‖ ≤
      ‖rankSelectedNormalRestriction data.forward x u‖ := by
  let e := rankSelectedNormalRestrictionEquiv data.forward x
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖
  have hC : 0 ≤ C := by
    dsimp [C]
    exact norm_nonneg e.symm.toContinuousLinearMap
  have hbound : ‖u‖ ≤ C * ‖e u‖ := by
    have hidentity : e.symm (e u) = u := e.symm_apply_apply u
    calc
      ‖u‖ = ‖e.symm (e u)‖ := by rw [hidentity]
      _ ≤ C * ‖e u‖ := by
        exact e.symm.toContinuousLinearMap.le_opNorm (e u)
  have hfactor : (1 + C)⁻¹ * C ≤ 1 := by
    have hdenom : 0 < 1 + C := by linarith
    calc
      (1 + C)⁻¹ * C = C / (1 + C) := by field_simp
      _ ≤ 1 := (div_le_one₀ hdenom).2 (by linarith)
  have hscale_nonneg : 0 ≤ (1 + C)⁻¹ := by positivity
  have hscaled : (1 + C)⁻¹ * ‖u‖ ≤ (1 + C)⁻¹ * (C * ‖e u‖) :=
    mul_le_mul_of_nonneg_left hbound hscale_nonneg
  have hright : (1 + C)⁻¹ * (C * ‖e u‖) ≤ ‖e u‖ := by
    calc
      (1 + C)⁻¹ * (C * ‖e u‖) = ((1 + C)⁻¹ * C) * ‖e u‖ := by ring
      _ ≤ 1 * ‖e u‖ := mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ = ‖e u‖ := by ring
  have he : e u = rankSelectedNormalRestriction data.forward x u := by
    change (rankSelectedNormalRestrictionEquiv data.forward x) u = _
    rfl
  change (1 + C)⁻¹ * ‖u‖ ≤ ‖rankSelectedNormalRestriction data.forward x u‖
  rw [← he]
  exact hscaled.trans hright

end

end VPSP.P2NSRSDerivedNormalScale

#print axioms VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale_pos
#print axioms
  VPSP.P2NSRSDerivedNormalScale.derivedNormalLowerScale_mul_norm_le_rankSelectedNormalRestriction
