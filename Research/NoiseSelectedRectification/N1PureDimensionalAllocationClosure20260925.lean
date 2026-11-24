import Research.NoiseSelectedRectification.N1PureDimensionalFiniteNoiseProducer20260925
import Research.NoiseSelectedRectification.N1PureDimensionalGaussianIntegration20260925
import Research.NoiseSelectedRectification.N1PureDimensionalTangentIntegration20260925
import Research.NoiseSelectedRectification.N1NormalRankPartitionFiniteNoiseReassembly20260925
import Research.NoiseSelectedRectification.N1JointEnergySafeCertifiedAllocation20260925

/-! Concrete allocation handoff for the pure-dimensional route. -/
namespace VPSP.N1PureDimensionalAllocationClosure20260925

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2LinearProductRescaling
open VPSP.P2FullRectangleRescaledDCT
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1PureDimensionalEnergySafeCaller20260925
open VPSP.N1PureDimensionalGaussianIntegration20260925
open VPSP.N1PureDimensionalFiniteNoiseProducer20260925
open VPSP.N1PureDimensionalTangentIntegration20260925
open VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925
open VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.P2NSRSIntrinsicGqBudget

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

def pureDimensionalRankFactor
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2) *
    ENNReal.ofReal (3 ^ r) * ENNReal.ofReal prior.normalizingConstant *
    ENNReal.ofReal ((2 * Real.pi) ^ ((r : ℝ) / 2))

theorem pureDimensionalRankFactor_ne_top
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) (r : ℕ) :
    pureDimensionalRankFactor prior r ≠ ∞ := by
  unfold pureDimensionalRankFactor
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top

/- The pointwise pure normal integration estimate is converted to the exact
 finite-noise cell inequality.  The only coefficient left is rank-dependent. -/
theorem finiteNoiseCellMass_le_pureDimensionalRankFactor
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ) (alpha : ι) {x : NSRSAmbient d}
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hcell : MeasurableSet cell)
    (hcellsub : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (howned : ∀ t ∈ cell, actualZeroSlice data hclean x t ∈ data.stratum alpha) :
    finiteNoiseCellMass hclean prior stratumDim alpha x r epsilon cell ≤
      pureDimensionalRankFactor prior (data.normalRank x) *
        (∫⁻ t in cell, actualZeroSlicePrincipalChargeIntegrand data hclean x t
          ∂Measure.euclideanHausdorffMeasure (stratumDim alpha)) := by
  unfold finiteNoiseCellMass
  let ν : Measure ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :=
    Measure.euclideanHausdorffMeasure
    (stratumDim alpha)
  have hpoint : ∀ᵐ t ∂ν.restrict cell,
      (∫⁻ u : (fderiv ℝ data.forward x).toLinearMap.range,
        ENNReal.ofReal
          ((linearProductHaarFactor
            ((euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) x).trans
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
            ‖rescaledRectangleIntegrand
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) x x).fst r
              (closedBall (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) x x).snd r)
              (actualRawResidual data hclean x)
              (actualRawMultiplier hclean prior x) epsilon (u, t)‖)) ≤
      pureDimensionalRankFactor prior (data.normalRank x) *
        actualZeroSlicePrincipalChargeIntegrand data hclean x t := by
    apply ae_restrict_bound_of_ae_on_cell cell hcell
    filter_upwards [] with t ht
    have hz := howned t ht
    have hnormalpos : 0 < data.normalGram (actualZeroSlice data hclean x t) :=
      VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum data alpha hz
    have hnormal := lintegral_literal_normalSection_le_purePrincipal
      hclean prior stratumDim hdim alpha hx I hxI
        hr hepsilon hgeom t (hcellsub ht) hz
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let J := normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
    let W := data.gaussianWeight (actualZeroSlice data hclean x t) /
      data.normalGram (actualZeroSlice data hclean x t)
    have hcharge : actualZeroSlicePrincipalChargeIntegrand data hclean x t =
        ENNReal.ofReal J * ENNReal.ofReal W := by
      rfl
    rw [hcharge]
    convert hnormal using 1
    simp only [pureDimensionalRankFactor]
    have hC : 0 ≤ (5 : ℝ) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2 := by positivity
    have hD : 0 ≤ (3 : ℝ) ^ data.normalRank x := by positivity
    have hP : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
    have hJ : 0 ≤ J := normalGramFactor_nonneg _
    have hW : 0 ≤ W := div_nonneg (Real.exp_pos _).le hnormalpos.le
    have hG : 0 ≤ (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) := by positivity
    try simp only [ENNReal.ofReal_mul]
    rw [← ENNReal.ofReal_mul hJ]
    simp only [mul_assoc]
    rw [← ENNReal.ofReal_mul hG]
    rw [← ENNReal.ofReal_mul hP]
    rw [← ENNReal.ofReal_mul hD]
    rw [← ENNReal.ofReal_mul hC]
    have hbase : 0 ≤ (5 : ℝ) ^ Module.finrank ℝ (NSRSAmbient d) *
        (Real.exp 2 * (3 ^ data.normalRank x *
          (prior.normalizingConstant * (J * W)))) := by
      have hgw : 0 ≤ data.gaussianWeight (actualZeroSlice data hclean x t) := by
        dsimp [NSRSFibreSkeleton.gaussianWeight]
        positivity
      positivity
    simp only [mul_assoc]
    conv_lhs =>
      congr
      ring_nf
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [J, W, p0, NSRSFibreSkeleton.normalRank]
    ring_nf
  exact lintegral_restrict_le_const_mul cell
    (pureDimensionalRankFactor prior (data.normalRank x))
    (pureDimensionalRankFactor_ne_top prior _) _ _ hpoint

/-! The same estimate instantiated on one certified allocation cell. -/
theorem certifiedFiniteNoiseMass_le_pureDimensionalRankFactor
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i ≤
      pureDimensionalRankFactor prior
          (data.normalRank (A.anchored.center i : NSRSAmbient d)) *
        allocatedPrincipalCharge data hclean stratumDim A owner i := by
  unfold certifiedFiniteNoiseMass allocatedPrincipalCharge
  simpa using
    (finiteNoiseCellMass_le_pureDimensionalRankFactor
      hclean prior stratumDim (owner i) hdim
      (hgeometry.centre_owned i)
      (hgeometry.pivot i) (hgeometry.centre_mem_pivot i)
      (A.radius_pos i).le hepsilon (hgeometry.energy_safe_geometry i)
      (A.anchored.tangentCell i) (A.anchored.tangent_measurable i)
      (A.tangent_subset i)
      (fun t ht => actualZeroSlice_mem_owner_of_exactCells
        data hclean stratumDim A owner hexact i t ht))

/-! Rank partition reassembly is now available once the joint allocation
interface is supplied.  The theorem is conditional on that explicit
allocation certificate and makes no uniform-in-rank shortcut. -/
theorem tsum_certifiedFiniteNoiseMass_le_pureDimensionalGlobalBudget
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner)
    (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≤
      (∑ r ∈ Finset.range (m + 1), pureDimensionalRankFactor prior r) *
        ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  apply tsum_finiteNoiseMass_le_globalBudget_of_rankFactors
    q data hclean stratumDim A owner
    (certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon)
    (pureDimensionalRankFactor prior)
  · intro i
    exact certifiedFiniteNoiseMass_le_pureDimensionalRankFactor
      hclean prior stratumDim hdim A owner hexact hgeometry hepsilon i
  · intro i
    exact allocatedPrincipalCharge_le_allocatedGqCharge
      q data hclean stratumDim A owner hexact i

/-! The existing joint allocation constructor now yields an actual
existential global pure-dimensional bound.  This is the first unconditional
allocation-level consumer; only the upstream ownership/dimension hypotheses
remain explicit. -/
theorem exists_jointAllocation_pureDimensionalGlobalBudget
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≤
        (∑ r ∈ Finset.range (m + 1), pureDimensionalRankFactor prior r) *
          ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  obtain ⟨A, owner, hgeometry, _hstrengthened, hexact, _hsafe⟩ :=
    exists_jointEnergySafeCertifiedAllocation data hclean howner prior hne stratumDim hdim
  exact ⟨A, owner, hgeometry, hexact,
    tsum_certifiedFiniteNoiseMass_le_pureDimensionalGlobalBudget
      q hclean prior stratumDim hdim A owner hexact hgeometry hepsilon⟩

theorem exists_jointAllocation_pureDimensionalFiniteNoise_ne_top
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≠ ∞ := by
  obtain ⟨A, owner, hgeometry, _hstrengthened, hexact, _hsafe⟩ :=
    exists_jointEnergySafeCertifiedAllocation data hclean howner prior hne stratumDim hdim
  have hneTop := tsum_finiteNoiseMass_ne_top_of_rankFactors
    q data hclean stratumDim A owner
    (certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon)
    (pureDimensionalRankFactor prior)
    (fun r _ => pureDimensionalRankFactor_ne_top prior r)
    hbudget
    (fun i => certifiedFiniteNoiseMass_le_pureDimensionalRankFactor
      hclean prior stratumDim hdim A owner hexact hgeometry hepsilon i)
    (fun i => allocatedPrincipalCharge_le_allocatedGqCharge
      q data hclean stratumDim A owner hexact i)
  exact ⟨A, owner, hgeometry, hexact, hneTop⟩

end
end VPSP.N1PureDimensionalAllocationClosure20260925

#print axioms VPSP.N1PureDimensionalAllocationClosure20260925.finiteNoiseCellMass_le_pureDimensionalRankFactor
#print axioms VPSP.N1PureDimensionalAllocationClosure20260925.certifiedFiniteNoiseMass_le_pureDimensionalRankFactor
#print axioms VPSP.N1PureDimensionalAllocationClosure20260925.tsum_certifiedFiniteNoiseMass_le_pureDimensionalGlobalBudget
#print axioms VPSP.N1PureDimensionalAllocationClosure20260925.exists_jointAllocation_pureDimensionalGlobalBudget
#print axioms VPSP.N1PureDimensionalAllocationClosure20260925.exists_jointAllocation_pureDimensionalFiniteNoise_ne_top
