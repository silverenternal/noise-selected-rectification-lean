import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Literal area lower bounds for canonical slice charge

A refined actual-zero-slice area identity can contribute to the canonical
`G_q` charge only after its physical piece is shown to lie inside one literal
canonical allocated slice and the same `G_q` density is bounded below there.
This file supplies precisely that measure-theoretic bridge.  It neither
identifies an ambient allocated cell with a zero slice nor derives the density
lower bound from NSR-S.
-/

namespace VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A Borel physical subfibre with a verified local area value charges the
canonical `G_q` budget from below when it lies in one allocated labelled slice
and the literal `G_q` integrand has a lower bound on that subfibre. -/
theorem ennreal_mul_localArea_le_sliceCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (k : ℕ) (B : Set (NSRSAmbient d))
    (hsub : B ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k)
    (c localArea : ℝ≥0∞)
    (hdensity : ∀ z ∈ B, c ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z))
    (hdim : stratumDim (nearLevelCanonicalAllocationLabel
      data hclean howner hnonescape hne k) = n)
    (harea : Measure.euclideanHausdorffMeasure n B = localArea) :
    c * localArea ≤ sliceCharge q data hclean howner hnonescape hne stratumDim k := by
  rw [sliceCharge_eq_ownerMeasure]
  unfold closedGridIntrinsicGqStratumMeasure
  have hs : MeasurableSet (nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k) :=
    measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hs_sub : nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k ⊆
      data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k) := by
    intro z hz
    exact hz.2
  rw [inter_eq_left.mpr hs_sub]
  have hmono :
      ∫⁻ z in B, c ∂Measure.euclideanHausdorffMeasure
        (stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k)) ≤
      ∫⁻ z in B, ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
        ∂Measure.euclideanHausdorffMeasure
          (stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k)) := by
    apply setLIntegral_mono
      (measurable_closedGridIntrinsicGqBudgetIntegrand q data hclean.1)
    exact hdensity
  calc
    c * localArea = ∫⁻ z in B, c ∂Measure.euclideanHausdorffMeasure
        (stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k)) := by
      rw [← harea, hdim]
      exact (setLIntegral_const B c).symm
    _ ≤ ∫⁻ z in B, ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
        ∂Measure.euclideanHausdorffMeasure
          (stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k)) := hmono
    _ ≤ ∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
        data hclean howner hnonescape hne k, ENNReal.ofReal
          (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
          ∂Measure.euclideanHausdorffMeasure
            (stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k)) :=
      lintegral_mono_set hsub

/-- Convenient form for a refined actual-slice certificate: once its image is
literally a Borel subpiece of the canonical allocated slice, its supplied
Hausdorff-area identity may be used as `localArea` in the preceding theorem. -/
theorem ennreal_mul_actualSliceArea_le_sliceCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (k n : ℕ) (actualSlice : Set (NSRSAmbient d))
    (hsub : actualSlice ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k)
    (c localArea : ℝ≥0∞)
    (hdensity : ∀ z ∈ actualSlice, c ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z))
    (hdim : stratumDim (nearLevelCanonicalAllocationLabel
      data hclean howner hnonescape hne k) = n)
    (harea : Measure.euclideanHausdorffMeasure n actualSlice = localArea) :
    c * localArea ≤ sliceCharge q data hclean howner hnonescape hne stratumDim k :=
  ennreal_mul_localArea_le_sliceCharge q data hclean howner hnonescape hne stratumDim
    k actualSlice hsub c localArea hdensity hdim harea

end
end VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

#print axioms VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921.ennreal_mul_localArea_le_sliceCharge
#print axioms VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921.ennreal_mul_actualSliceArea_le_sliceCharge
