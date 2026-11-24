import Research.NoiseSelectedRectification.N2SelectedZeroSectionWeightedGqBudget20260926
import Research.NoiseSelectedRectification.N1EnergySafeIntegratedFiniteNoiseCharge20260925

/-! A same-promoted-cell charge bound for N1's rescaled finite-noise normal
rectangle. Its transfer to the entire physical selected cell is stated as a
separate explicit image-incidence premise. -/

namespace VPSP.N1N2PromotedFiniteNoiseGqCharge20260927

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression

noncomputable section

/-- N1 normal integration on a compact part of the *actual selected* zero
section. The extra pointwise premise compares the live principal density to
the actual selected zero-section Gaussian area density; the existing G_q
bound then charges it to this very promoted cell's physical stratum slice. -/
theorem promoted_compact_normalMass_le_selected_cellGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker = k)
    (hstratumDim : stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i) = k)
    (I : Finset (Fin m))
    (hxI : (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) ∈
      normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) r)
    (howned : ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r,
      actualZeroSlice data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) t ∈
        data.stratum (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i))
    (C K : ℝ≥0∞) (hC : C ≠ ∞) (hK : K ≠ ∞)
    (huniform : ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r,
      energySafeIntegratedFiniteNoiseFactor hclean prior
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) t ≤ C)
    (hprincipal : ∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num))
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r,
      actualZeroSlicePrincipalChargeIntegrand data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) t ≤
      K * (ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
        ENNReal.ofReal (data.gaussianWeight
          (selectedCellEuclideanInverse data hclean howner hnonescape hne i
            (WithLp.toLp 2
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num))
                (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
                (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).fst, t))))))
    {D : ℝ} (hD : 0 ≤ D)
    (hgramUpper : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i, data.normalGram z ≤ D) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩
      closedBall p0.snd r
    finiteNoiseCellMass hclean prior stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i)
      x r epsilon T ≤
      C * K * ENNReal.ofReal D *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne i,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩ closedBall p0.snd r
  let J := fun t => ENNReal.ofReal
    (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t)
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  let G := fun t => J t * ENNReal.ofReal (data.gaussianWeight (f t))
  have hT : MeasurableSet T :=
    (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne i).inter
      measurableSet_closedBall
  have hTsub : T ⊆ closedBall p0.snd r := Set.inter_subset_right
  have hN1 := finiteNoiseCellMass_le_mul_energySafePrincipalCharge
    hclean prior stratumDim α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
    I hxI hr hepsilon hgeom T hT hTsub howned C hC huniform
  have hprincipalInt : (∫⁻ t in T,
      actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure k) ≤
      K * (∫⁻ t in T, G t ∂Measure.euclideanHausdorffMeasure k) := by
    calc
      _ ≤ ∫⁻ t in T, K * G t ∂Measure.euclideanHausdorffMeasure k := by
        apply setLIntegral_mono' hT
        exact hprincipal
      _ = _ := by rw [lintegral_const_mul' _ _ hK]
  have hselected : (∫⁻ t in T, G t ∂Measure.euclideanHausdorffMeasure k) ≤
      selectedZeroCellGaussianArea data hclean howner hnonescape hne i := by
    have hmono : (∫⁻ t in T, G t ∂Measure.euclideanHausdorffMeasure k) ≤
        (∫⁻ t in selectedZeroNormalSection data hclean howner hnonescape hne i,
          G t ∂Measure.euclideanHausdorffMeasure k) :=
      lintegral_mono_set Set.inter_subset_left
    simpa only [selectedZeroCellGaussianArea, hdim, G, J, f, T, x, p0] using hmono
  have hGq := selectedZeroCellGaussianArea_le_cellGq_of_normalGram_bound
    q data hclean howner hnonescape hne i k hdim hD hgramUpper
  rw [hstratumDim] at hN1
  calc
    finiteNoiseCellMass hclean prior stratumDim α x r epsilon T ≤
      C * (∫⁻ t in T, actualZeroSlicePrincipalChargeIntegrand data hclean x t
        ∂Measure.euclideanHausdorffMeasure k) := hN1
    _ ≤ C * (K * (∫⁻ t in T, G t ∂Measure.euclideanHausdorffMeasure k)) :=
      by gcongr
    _ ≤ C * (K * selectedZeroCellGaussianArea data hclean howner hnonescape hne i) :=
      by gcongr
    _ ≤ C * (K * (ENNReal.ofReal D *
        (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne i,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
            ∂Measure.euclideanHausdorffMeasure k))) := by
      gcongr
    _ = _ := by ac_rfl

/-- A compact tangent section cannot exhaust a promoted cell when the same
selected zero-normal section has a point outside that tangent ball. The
remainder then contains a literal zero-residual physical point, so a positive
energy gap on that remainder is impossible. -/
theorem promoted_compact_tangent_remainder_contains_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    (r : ℝ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker)
    (ht : t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i)
    (hout : t ∉ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).snd r) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, u))
    ∃ z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩
      data.zeroFibre,
      z ∉ f '' (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall p0.snd r) ∧ data.residual z = 0 := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, u))
  have hfull := selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
    data hclean howner hnonescape hne i
  have hinj := selectedZeroNormalSection_inverse_injOn
    data hclean howner hnonescape hne i
  have hz : f t ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩
      data.zeroFibre := by
    rw [← hfull]
    exact ⟨t, ht, rfl⟩
  refine ⟨f t, hz, ?_, hz.2⟩
  rintro ⟨u, hu, hfu⟩
  have heq : u = t := hinj hu.1 ht hfu
  exact hout (heq ▸ hu.2)

/-- Once the physical-to-local-rectangle comparison is supplied for each
original selected cell with one uniform factor, the existing same-allocation
G_q budget bounds the sum of normalized *actual physical* finite-noise masses.
Finiteness additionally requires finite displayed factors and a finite G_q
sum. The per-cell premise is the precise unresolved off-fibre transport
obligation; no change of allocation is made here. -/
theorem tsum_promoted_physical_finiteNoiseMass_le_ownerGq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (epsilon : ℝ) (_hepsilon : 0 < epsilon)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ i, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker = k)
    (C K : ℝ≥0∞) {D : ℝ} (hD : 0 ≤ D)
    (hgramUpper : ∀ i z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i → data.normalGram z ≤ D)
    (hphysical : ∀ i,
      ENNReal.ofReal
        ((∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i,
          residualGaussianLikelihood data epsilon z ∂mu) /
            epsilon ^ data.normalRank
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)) ≤
        C * K * selectedZeroCellGaussianArea data hclean howner hnonescape hne i) :
    (∑' i, ENNReal.ofReal
      ((∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i,
        residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))) ≤
      C * K * ENNReal.ofReal D *
        (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha) := by
  have hcells := tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
    q k data hclean howner hnonescape hne stratumDim hdim hcellDim hD hgramUpper
  calc
    (∑' i, ENNReal.ofReal
      ((∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i,
        residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))) ≤
      ∑' i, C * K * selectedZeroCellGaussianArea data hclean howner hnonescape hne i := by
        apply ENNReal.tsum_le_tsum
        exact hphysical
    _ = C * K * (∑' i, selectedZeroCellGaussianArea data hclean howner hnonescape hne i) := by
      simp only [mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ C * K * (ENNReal.ofReal D *
      (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha)) := by
        gcongr
    _ = _ := by ac_rfl

end
end VPSP.N1N2PromotedFiniteNoiseGqCharge20260927

#print axioms VPSP.N1N2PromotedFiniteNoiseGqCharge20260927.promoted_compact_normalMass_le_selected_cellGq

#print axioms VPSP.N1N2PromotedFiniteNoiseGqCharge20260927.promoted_compact_tangent_remainder_contains_zero

#print axioms VPSP.N1N2PromotedFiniteNoiseGqCharge20260927.tsum_promoted_physical_finiteNoiseMass_le_ownerGq
