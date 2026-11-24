import Research.NoiseSelectedRectification.P2LinearProductRescaling
import Research.NoiseSelectedRectification.G2_2EuclideanCoordinateProductPullback20260921
import Research.NoiseSelectedRectification.P2NSRSSourceLocalNormalSectionEstimate
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Finite-dimensional linear product subclass for G2-2

For a globally linear finite-dimensional coordinate map, the missing
normal×tangent Radon--Nikodym calibration is derivable: Haar uniqueness gives
the scalar and its positive reciprocal gives a globally weighted pushforward
to literal product volume.  This is a genuine closed G2-2 transport subclass;
it does not say that a nonlinear NSR-S inverse chart has this property.
-/
namespace VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2LinearProductRescaling
open VPSP.G2_2EuclideanCoordinateProductPullback20260921

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- The reciprocal of the derived Haar factor gives an exact global weighted
pushforward from the Euclidean source to literal normal×tangent product
volume. -/
theorem map_withDensity_inv_linearProductHaarFactor_eq_productVolume
    (e : E ≃L[ℝ] A × T) :
    Measure.map e (volume.withDensity fun _ =>
      ((linearProductHaarFactor e : ℝ≥0∞)⁻¹)) =
      (volume : Measure A).prod (volume : Measure T) := by
  rw [withDensity_const, Measure.map_smul, map_linearProduct_eq]
  change (↑(linearProductHaarFactor e) : ℝ≥0∞)⁻¹ •
    ((↑(linearProductHaarFactor e) : ℝ≥0∞) •
      ((volume : Measure A).prod (volume : Measure T))) = _
  rw [smul_smul]
  have hpos : (0 : ℝ≥0∞) < (linearProductHaarFactor e : ℝ≥0∞) := by
    exact_mod_cast linearProductHaarFactor_pos e
  rw [ENNReal.inv_mul_cancel hpos.ne' ENNReal.coe_ne_top]
  simp

/-- Restricting the global weighted linear COV supplies the exact
measure-level premise consumed by the refined G2-2 product bridge. -/
theorem map_withDensity_inv_linearProductHaarFactor_restrict_eq_product_restrict_image
    (e : E ≃L[ℝ] A × T) (C : Set E) (hC : MeasurableSet C) :
    Measure.map e ((volume.restrict C).withDensity fun _ =>
      ((linearProductHaarFactor e : ℝ≥0∞)⁻¹)) =
      ((volume : Measure A).prod (volume : Measure T)).restrict (e '' C) := by
  rw [← restrict_withDensity hC]
  let me : E ≃ᵐ A × T := e.toHomeomorph.toMeasurableEquiv
  calc
    Measure.map e ((volume.withDensity fun _ =>
        ((linearProductHaarFactor e : ℝ≥0∞)⁻¹)).restrict C) =
        (Measure.map e (volume.withDensity fun _ =>
          ((linearProductHaarFactor e : ℝ≥0∞)⁻¹))).restrict (e '' C) := by
      have hpre : e ⁻¹' (e '' C) = C := by
        ext z
        constructor
        · rintro ⟨w, hw, hzw⟩
          simpa [e.injective hzw.symm] using hw
        · intro hz
          exact ⟨z, hz, rfl⟩
      symm
      calc
        (Measure.map e (volume.withDensity fun _ =>
          ((linearProductHaarFactor e : ℝ≥0∞)⁻¹))).restrict (e '' C) =
            Measure.map e ((volume.withDensity fun _ =>
              ((linearProductHaarFactor e : ℝ≥0∞)⁻¹)).restrict
                (e ⁻¹' (e '' C))) :=
          Measure.restrict_map me.measurable
            (me.measurableEmbedding.measurableSet_image.mpr hC)
        _ = Measure.map e ((volume.withDensity fun _ =>
              ((linearProductHaarFactor e : ℝ≥0∞)⁻¹)).restrict C) := by rw [hpre]
    _ = ((volume : Measure A).prod (volume : Measure T)).restrict (e '' C) := by
      rw [map_withDensity_inv_linearProductHaarFactor_eq_productVolume e]


/-- The same closed calibration in the Euclidean `WithLp 2` coordinate form
used by NSR-S.  The displayed map is exactly the frozen derivative coordinate
map followed by `WithLp.ofLp`; its density is derived from that actual linear
equivalence, not assumed. -/
theorem map_withDensity_inv_haarFactor_withLpLinear_eq_productVolume
    (e : E ≃L[ℝ] WithLp 2 (A × T)) :
    Measure.map (fun w : E => WithLp.ofLp (e w))
      (volume.withDensity fun _ =>
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ≥0∞)⁻¹)) =
      (volume : Measure A).prod (volume : Measure T) := by
  have hmap : (fun w : E => WithLp.ofLp (e w)) =
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) := by
    funext w
    rfl
  rw [hmap]
  exact map_withDensity_inv_linearProductHaarFactor_eq_productVolume
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T))

/-- Restricted Euclidean NSR-S frozen-coordinate cells inherit the exact
weighted product transport in the global linear subclass. -/
theorem map_withDensity_inv_haarFactor_withLpLinear_restrict_eq_product_restrict_image
    (e : E ≃L[ℝ] WithLp 2 (A × T)) (C : Set E) (hC : MeasurableSet C) :
    Measure.map (fun w : E => WithLp.ofLp (e w))
      ((volume.restrict C).withDensity fun _ =>
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ≥0∞)⁻¹)) =
      ((volume : Measure A).prod (volume : Measure T)).restrict
        ((fun w : E => WithLp.ofLp (e w)) '' C) := by
  have hmap : (fun w : E => WithLp.ofLp (e w)) =
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) := by
    funext w
    rfl
  rw [hmap]
  exact map_withDensity_inv_linearProductHaarFactor_restrict_eq_product_restrict_image
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) C hC


open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSSourceLocalNormalSectionEstimate

/-- The preceding global linear product COV applies directly to the actual
frozen rank-selected derivative of every finite-dimensional NSR-S datum.  It
closes the *measure calibration* part of G2-2 for that frozen linear map;
using it for a nonlinear physical cell still requires the separate inverse
COV and density-identification premises. -/
theorem nsrs_frozenDerivative_global_weighted_productCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d) :
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let J : NSRSAmbient d → ℝ≥0∞ := fun _ =>
      ((linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
          (SourceNormal data x) (SourceTangent data x)) :
          NSRSAmbient d ≃L[ℝ] SourceNormal data x × SourceTangent data x) : ℝ≥0∞)⁻¹)
    Measure.map (fun w : NSRSAmbient d => WithLp.ofLp (e w))
      (volume.withDensity J) =
      (volume : Measure (SourceNormal data x)).prod (volume : Measure (SourceTangent data x)) := by
  dsimp
  exact map_withDensity_inv_haarFactor_withLpLinear_eq_productVolume
    (euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x)

/-- Its restriction gives the exact G2-2 cell-level weighted pushforward for
every measurable frozen-coordinate cell. -/
theorem nsrs_frozenDerivative_weighted_productCOV_restrict
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (C : Set (NSRSAmbient d)) (hC : MeasurableSet C) :
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let J : NSRSAmbient d → ℝ≥0∞ := fun _ =>
      ((linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
          (SourceNormal data x) (SourceTangent data x)) :
          NSRSAmbient d ≃L[ℝ] SourceNormal data x × SourceTangent data x) : ℝ≥0∞)⁻¹)
    Measure.map (fun w : NSRSAmbient d => WithLp.ofLp (e w))
      ((volume.restrict C).withDensity J) =
      ((volume : Measure (SourceNormal data x)).prod
        (volume : Measure (SourceTangent data x))).restrict
        ((fun w : NSRSAmbient d => WithLp.ofLp (e w)) '' C) := by
  dsimp
  exact map_withDensity_inv_haarFactor_withLpLinear_restrict_eq_product_restrict_image
    (euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x) C hC

end
end VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923

#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.map_withDensity_inv_linearProductHaarFactor_eq_productVolume
#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.map_withDensity_inv_linearProductHaarFactor_restrict_eq_product_restrict_image
#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.map_withDensity_inv_haarFactor_withLpLinear_eq_productVolume
#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.map_withDensity_inv_haarFactor_withLpLinear_restrict_eq_product_restrict_image
#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.nsrs_frozenDerivative_global_weighted_productCOV
#print axioms VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923.nsrs_frozenDerivative_weighted_productCOV_restrict
