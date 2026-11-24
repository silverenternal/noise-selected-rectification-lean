import Research.NoiseSelectedRectification.N1N2SelectedPrincipalExactGeometry20260927

/-! A common N1 energy-safe rectangle and owned selected zero-section ball,
with the local principal coefficient derived as the reciprocal live Gram floor. -/

namespace VPSP.N1N2CommonEnergySafeLocalGq20260927

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2OwnedSliceNormalGramContinuity
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N1N2PromotedFiniteNoiseGqCharge20260927
open VPSP.N1N2SelectedPrincipalExactGeometry20260927
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellLocalTangentArea20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

theorem energySafeGeometry_of_le
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    {r s : ℝ} (hrs : r ≤ s)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x s) :
    HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r := by
  intro p hp
  exact hgeom p ⟨closedBall_subset_closedBall hrs hp.1,
    closedBall_subset_closedBall hrs hp.2⟩

/-- All local hypotheses needed by the same-cell charge comparison hold on
one common positive radius. The coefficient is exactly `ofReal c⁻¹`. -/
theorem exists_common_energySafe_owned_principal_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∃ c > 0,
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      (∀ t ∈ closedBall p0.snd r,
        actualZeroSlice data hclean x t ∈ data.stratum α ∧
        c ≤ data.normalGram (f t) ∧
        actualZeroSlicePrincipalChargeIntegrand data hclean x t ≤
          ENNReal.ofReal c⁻¹ *
            (ENNReal.ofReal
              (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
              ENNReal.ofReal (data.gaussianWeight (f t)))) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨rE, hrE, hE, _⟩ :=
    exists_energySafeStrengthenedInverseRectangleGeometry_weightedLimit
      hclean howner prior α (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  obtain ⟨rP, hrP, c, hc, hP⟩ :=
    exists_owned_ball_principal_le_explicit_selectedGaussianArea
      data hclean howner hnonescape hne i
  obtain ⟨rO, hrO, hO, _, _, _⟩ :=
    exists_owned_inverseSlice_normalGram_continuous_ball data hclean howner α
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  obtain ⟨rA, hrA, hA⟩ :=
    exists_owned_ball_actualTangentJacobian_eq_selectedAreaDensity
      data hclean howner hnonescape hne i
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hO
  let r := min rE (min rP (min rO rA)) / 2
  have hmin : 0 < min rE (min rP (min rO rA)) :=
    lt_min hrE (lt_min hrP (lt_min hrO hrA))
  have hr : 0 < r := half_pos hmin
  have hrE' : r ≤ rE := (div_le_self hmin.le (by norm_num)).trans (min_le_left _ _)
  have hrP' : r < rP :=
    (div_lt_self hmin (by norm_num)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hrO' : r < rO :=
    (div_lt_self hmin (by norm_num)).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrA' : r < rA :=
    (div_lt_self hmin (by norm_num)).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, hr, c, hc, energySafeGeometry_of_le hclean x hrE' hE, ?_⟩
  intro t ht
  have htP : t ∈ ball p0.snd rP :=
    (closedBall_subset_ball hrP') ht
  have htO : t ∈ ball p0.snd rO :=
    (closedBall_subset_ball hrO') ht
  have htA : t ∈ ball p0.snd rA :=
    (closedBall_subset_ball hrA') ht
  have hf := selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
    data hclean howner hnonescape hne i t
  refine ⟨?_, (hP t htP).1, (hP t htP).2⟩
  rw [(hA t htA).1, hf]
  exact hO t htO

/-- The finite-noise rectangle on the common owned cell is charged to that
same selected cell's physical `G_q` slice, with the derived `1/c` factor. -/
theorem exists_sameCell_local_finiteNoise_le_derivedGramGq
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
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    {D : ℝ} (hD : 0 ≤ D)
    (hgramUpper : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i, data.normalGram z ≤ D) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∃ c > 0,
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      (∀ C : ℝ≥0∞, C ≠ ∞ →
        (∀ t ∈ selectedZeroNormalSection data hclean howner hnonescape hne i ∩
          closedBall p0.snd r,
          energySafeIntegratedFiniteNoiseFactor hclean prior x t ≤ C) →
        finiteNoiseCellMass hclean prior stratumDim α x r epsilon
          (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
            closedBall p0.snd r) ≤
          C * ENNReal.ofReal c⁻¹ * ENNReal.ofReal D *
            (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
              data hclean howner hnonescape hne i,
              ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
                ∂Measure.euclideanHausdorffMeasure k)) := by
  obtain ⟨r, hr, c, hc, hgeom, hlocal⟩ :=
    exists_common_energySafe_owned_principal_ball
      data hclean howner hnonescape hne i prior
  refine ⟨r, hr, c, hc, hgeom, ?_⟩
  intro C hC huniform
  exact promoted_compact_normalMass_le_selected_cellGq
    q k data hclean howner hnonescape hne i prior stratumDim
    hdim hstratumDim I hxI hr.le hepsilon hgeom
    (by intro t ht; exact (hlocal t ht.2).1)
    C (ENNReal.ofReal c⁻¹) hC ENNReal.ofReal_ne_top huniform
    (by intro t ht; exact (hlocal t ht.2).2.2)
    hD hgramUpper

end
end VPSP.N1N2CommonEnergySafeLocalGq20260927

#print axioms VPSP.N1N2CommonEnergySafeLocalGq20260927.exists_common_energySafe_owned_principal_ball
#print axioms VPSP.N1N2CommonEnergySafeLocalGq20260927.exists_sameCell_local_finiteNoise_le_derivedGramGq
