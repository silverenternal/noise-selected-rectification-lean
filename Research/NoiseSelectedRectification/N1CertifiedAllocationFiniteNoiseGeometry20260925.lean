import Research.NoiseSelectedRectification.N1GenericFiniteNoiseIntegratedCharge20260925
import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925

/-!
# Certified-allocation geometry for the finite-noise cell bound

This module records exactly the geometric information which a certified
allocation must retain in order to instantiate the finite-noise cell theorem.
It also isolates the remaining global issue as one explicit uniform-factor
predicate.  No uniform bound is inferred from the intrinsic `G_q` budget.
-/

namespace VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSPivotNormalScale VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualTangentSliceArea
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1GenericRelativeNormalMultiplierClosure20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1GenericClosedGridDerivativeOscillation20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The exact extra data erased by the radius-only allocation: the owner of
the centre, one valid finite pivot, and strengthened inverse geometry on the
same retained radius. -/
structure HasStrengthenedFiniteNoiseCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) where
  centre_owned : ∀ i,
    (A.anchored.center i : NSRSAmbient d) ∈ data.stratum (owner i)
  pivot : ℕ → Finset (Fin m)
  centre_mem_pivot : ∀ i,
    (A.anchored.center i : NSRSAmbient d) ∈
      normalPivotCell data.forward (pivot i)
  strengthened_geometry : ∀ i,
    HasStrengthenedInverseRectangleGeometry hclean
      (A.anchored.center i : NSRSAmbient d) (A.radius i)

/-- The only analytic uniformity premise left after exact normal and tangent
integration.  It is stated on the literal allocated tangent cells. -/
def HasUniformIntegratedFiniteNoiseFactor
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (C : ℝ≥0∞) : Prop :=
  ∀ i t, t ∈ A.anchored.tangentCell i →
    integratedFiniteNoiseFactor hclean prior
      (A.anchored.center i : NSRSAmbient d) t ≤ C

/-- A centre-only bound for the explicit integrated factor.  The added `+1`
in `M` makes the power monotone up to the ambient dimension. -/
def integratedFiniteNoiseCentreBound
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) : ℝ≥0∞ :=
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let rho := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
    Real.exp ((‖x‖ + rho) ^ 2 / 2)
  let D0 := M ^ Module.finrank ℝ (NSRSAmbient d) /
    (sigma / 2) ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  ENNReal.ofReal (Crel * D0 * prior.normalizingConstant) *
    ENNReal.ofReal ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2))

/-- Strengthened geometry makes the tangent-dependent derivative factor
finite and bounded by an explicit centre-only number on the whole retained
tangent ball. -/
theorem integratedFiniteNoiseFactor_le_centreBound
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) {r : ℝ}
    (hgeom : HasStrengthenedInverseRectangleGeometry hclean x r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r) :
    integratedFiniteNoiseFactor hclean prior x t ≤
      integratedFiniteNoiseCentreBound data hclean prior x := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let z := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let F := fderiv ℝ data.forward z
  let n := Module.finrank ℝ (canonicalNormalSpace F)
  let N := Module.finrank ℝ (submersionNormalSpace data.forward x)
  have hr : 0 ≤ r := (dist_nonneg).trans (mem_closedBall.mp ht)
  have hp : (p0.fst, t) ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r :=
    ⟨mem_closedBall_self hr, ht⟩
  have hzball : z ∈ ball x
      (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x) := by
    simpa [z, p0, actualZeroSlice] using (hgeom (p0.fst, t) hp).2.2.2
  have hosc := fderiv_oscillation_le_on_strengthenedRadius
    data hclean.1 x z hzball
  have hFnorm : ‖F‖ ≤ M := by
    dsimp [F, M, sigma]
    calc
      ‖fderiv ℝ data.forward z‖ ≤
          ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ +
            ‖fderiv ℝ data.forward x‖ := by
              simpa only [sub_add_cancel] using
                norm_add_le (fderiv ℝ data.forward z - fderiv ℝ data.forward x)
                  (fderiv ℝ data.forward x)
      _ ≤ gluedPivotDerivativeCramerScale data.forward x / 2 +
          ‖fderiv ℝ data.forward x‖ := by gcongr
      _ ≤ ‖fderiv ℝ data.forward x‖ +
          gluedPivotDerivativeCramerScale data.forward x / 2 + 1 := by linarith
  have hrestrict : ‖canonicalNormalRestriction F‖ ≤ ‖F‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
    intro v
    exact ContinuousLinearMap.le_opNorm F (v : NSRSAmbient d)
  have hM : 1 ≤ M := by
    dsimp [M, sigma]
    have hs := (gluedPivotDerivativeCramerScale_pos data.forward x).le
    linarith [norm_nonneg (fderiv ℝ data.forward x)]
  have hn : n ≤ Module.finrank ℝ (NSRSAmbient d) := by
    exact Submodule.finrank_le (canonicalNormalSpace F)
  have hpow : ‖canonicalNormalRestriction F‖ ^ n ≤
      M ^ Module.finrank ℝ (NSRSAmbient d) := by
    exact (pow_le_pow_left₀ (norm_nonneg (canonicalNormalRestriction F))
      (hrestrict.trans hFnorm) n).trans
      (pow_le_pow_right₀ hM hn)
  have hc : 0 ≤ (sigma / 2) ^ N := by
    exact pow_nonneg (div_nonneg
      (gluedPivotDerivativeCramerScale_pos data.forward x).le (by norm_num)) _
  have hD : ‖canonicalNormalRestriction F‖ ^ n / (sigma / 2) ^ N ≤
      M ^ Module.finrank ℝ (NSRSAmbient d) / (sigma / 2) ^ N :=
    div_le_div_of_nonneg_right hpow hc
  have hprior : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  have hCrel : 0 ≤ (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
      Real.exp ((‖x‖ + closedGridDerivativeStrengthenedUsableRadius
        data hclean.1 x) ^ 2 / 2) := by
    apply mul_nonneg
    · exact pow_nonneg (div_nonneg (zero_le_one.trans hM)
        (div_nonneg (gluedPivotDerivativeCramerScale_pos data.forward x).le
          (by norm_num))) _
    · exact Real.exp_nonneg _
  unfold integratedFiniteNoiseFactor integratedFiniteNoiseCentreBound
  dsimp only
  gcongr

/-- A centre-only formulation of the global uniformity gate. -/
def HasUniformIntegratedFiniteNoiseCentreBound
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (C : ℝ≥0∞) : Prop :=
  ∀ i, integratedFiniteNoiseCentreBound data hclean prior
    (A.anchored.center i : NSRSAmbient d) ≤ C

/-- Retained strengthened geometry reduces the tangent-uniform factor gate to
the countable sequence of explicit centre bounds. -/
theorem uniformIntegratedFiniteNoiseFactor_of_centreBound
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hgeometry : HasStrengthenedFiniteNoiseCells data hclean A owner)
    (C : ℝ≥0∞)
    (hcentre : HasUniformIntegratedFiniteNoiseCentreBound
      data hclean prior A C) :
    HasUniformIntegratedFiniteNoiseFactor data hclean prior A C := by
  intro i t ht
  exact (integratedFiniteNoiseFactor_le_centreBound data hclean prior
    (A.anchored.center i : NSRSAmbient d)
    (hgeometry.strengthened_geometry i) t (A.tangent_subset i ht)).trans
      (hcentre i)

/-- Pointwise finiteness of countably many cell constants does not by itself
produce one finite uniform constant.  This abstract obstruction is why the
centre-uniform gate above cannot be discharged by merely proving every
centre bound finite. -/
theorem no_finite_uniform_bound_for_natCast :
    ¬ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, (n : ℝ≥0∞) ≤ C := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C.toReal
  have hlt : C < (n : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hC (ENNReal.natCast_ne_top n)).mp
    simpa using hn
  exact (not_lt_of_ge (hall n)) hlt

/-- The literal finite-noise mass sequence attached to the certified
allocation. -/
def certifiedFiniteNoiseMass
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (epsilon : ℝ) (i : ℕ) : ℝ≥0∞ :=
  finiteNoiseCellMass hclean prior stratumDim (owner i)
    (A.anchored.center i : NSRSAmbient d) (A.radius i) epsilon
    (A.anchored.tangentCell i)

/-- Membership in an exact allocated tangent cell gives literal membership
of its zero slice in the recorded owner stratum. -/
theorem actualZeroSlice_mem_owner_of_exactCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (i : ℕ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (A.anchored.center i : NSRSAmbient d))
      (A.anchored.center i : NSRSAmbient d)).toLinearMap.ker)
    (ht : t ∈ A.anchored.tangentCell i) :
    actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) t ∈
      data.stratum (owner i) := by
  apply hexact.cell_owned i
  rw [← A.anchored.slice_image_eq i]
  exact ⟨t, ht, rfl⟩

theorem integratedFiniteNoiseCentreBound_ne_top
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu) (x : NSRSAmbient d) :
    integratedFiniteNoiseCentreBound data hclean prior x ≠ ∞ := by
  unfold integratedFiniteNoiseCentreBound
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Minimal promoted-density absorption: charge each exact principal cell by
its explicit centre factor.  This is a named stronger quantity, not the
unweighted intrinsic `G_q` budget. -/
def allocatedPromotedFiniteNoiseCharge
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (i : ℕ) : ℝ≥0∞ :=
  integratedFiniteNoiseCentreBound data hclean prior
      (A.anchored.center i : NSRSAmbient d) *
    allocatedPrincipalCharge data hclean stratumDim A owner i

/-- With retained strengthened geometry, every literal finite-noise cell is
bounded by its matching promoted principal charge, without a global
supremum. -/
theorem certifiedFiniteNoiseMass_le_promotedCharge
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i ≤
      allocatedPromotedFiniteNoiseCharge data hclean prior stratumDim A owner i := by
  unfold certifiedFiniteNoiseMass allocatedPromotedFiniteNoiseCharge
  apply finiteNoiseCellMass_le_mul_principalCharge
    hclean prior stratumDim (owner i) (hgeometry.centre_owned i)
    (hgeometry.pivot i) (hgeometry.centre_mem_pivot i)
    (A.radius_pos i).le hepsilon (hgeometry.strengthened_geometry i)
    (A.anchored.tangentCell i) (A.anchored.tangent_measurable i)
    (A.tangent_subset i)
    (actualZeroSlice_mem_owner_of_exactCells
      data hclean stratumDim A owner hexact i)
    (integratedFiniteNoiseCentreBound data hclean prior
      (A.anchored.center i : NSRSAmbient d))
    (integratedFiniteNoiseCentreBound_ne_top data hclean prior _)
  intro t ht
  exact integratedFiniteNoiseFactor_le_centreBound data hclean prior _
    (hgeometry.strengthened_geometry i) t (A.tangent_subset i ht)

/-- The promoted principal charge is bounded by the correspondingly weighted
same-cell `G_q` charge. -/
theorem allocatedPromotedFiniteNoiseCharge_le_weightedGqCharge
    {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (i : ℕ) :
    allocatedPromotedFiniteNoiseCharge data hclean prior stratumDim A owner i ≤
      integratedFiniteNoiseCentreBound data hclean prior
          (A.anchored.center i : NSRSAmbient d) *
        allocatedGqCharge q data hclean stratumDim A i := by
  exact mul_le_mul_left'
    (allocatedPrincipalCharge_le_allocatedGqCharge
      q data hclean stratumDim A owner hexact i) _

/-- A finite weighted-`G_q` sum is the exact promoted-density replacement
for a global uniform factor. -/
theorem tsum_certifiedFiniteNoiseMass_ne_top_of_weightedGq
    {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hweighted : (∑' i,
      integratedFiniteNoiseCentreBound data hclean prior
          (A.anchored.center i : NSRSAmbient d) *
        allocatedGqCharge q data hclean stratumDim A i) ≠ ∞) :
    (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≠ ∞ := by
  apply ne_top_of_le_ne_top hweighted
  calc
    (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≤
      ∑' i, allocatedPromotedFiniteNoiseCharge
        data hclean prior stratumDim A owner i :=
      ENNReal.tsum_le_tsum (certifiedFiniteNoiseMass_le_promotedCharge
        data hclean prior stratumDim A owner hexact hgeometry hepsilon)
    _ ≤ ∑' i, integratedFiniteNoiseCentreBound data hclean prior
          (A.anchored.center i : NSRSAmbient d) *
        allocatedGqCharge q data hclean stratumDim A i :=
      ENNReal.tsum_le_tsum (allocatedPromotedFiniteNoiseCharge_le_weightedGqCharge
        q data hclean prior stratumDim A owner hexact)

/-- The retained geometry plus one finite uniform factor produces exactly
the existing same-allocation consumer premise. -/
theorem hasSameAllocationFiniteNoiseCellBound_of_strengthened
    {mu : Measure (NSRSAmbient d)}
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (huniform : HasUniformIntegratedFiniteNoiseFactor data hclean prior A C) :
    HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      (certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon) C := by
  intro i
  unfold certifiedFiniteNoiseMass
  apply finiteNoiseCellMass_le_mul_principalCharge
    hclean prior stratumDim (owner i) (hgeometry.centre_owned i)
    (hgeometry.pivot i) (hgeometry.centre_mem_pivot i)
    (A.radius_pos i).le hepsilon (hgeometry.strengthened_geometry i)
    (A.anchored.tangentCell i) (A.anchored.tangent_measurable i)
    (A.tangent_subset i)
    (actualZeroSlice_mem_owner_of_exactCells
      data hclean stratumDim A owner hexact i) C hC
    (huniform i)

end

end VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925

#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.actualZeroSlice_mem_owner_of_exactCells
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.integratedFiniteNoiseFactor_le_centreBound
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.uniformIntegratedFiniteNoiseFactor_of_centreBound
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.no_finite_uniform_bound_for_natCast
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.hasSameAllocationFiniteNoiseCellBound_of_strengthened
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.certifiedFiniteNoiseMass_le_promotedCharge
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.allocatedPromotedFiniteNoiseCharge_le_weightedGqCharge
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925.tsum_certifiedFiniteNoiseMass_ne_top_of_weightedGq
