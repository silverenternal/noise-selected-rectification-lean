import Research.NoiseSelectedRectification.N1N2PromotedFiniteNoiseGqCharge20260927
import Research.NoiseSelectedRectification.N2SelectedCellLocalTangentArea20260926
import Research.NoiseSelectedRectification.P2OwnedSliceNormalGramContinuity

/-! The tangent component of the N1 principal density is exactly the
selected zero-section metric Jacobian on the owned local tangent ball. The
only remaining pointwise multiplier is the reciprocal live normal Gram. -/

namespace VPSP.N1N2SelectedPrincipalExactGeometry20260927

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSFixedLevelSlice VPSP.P2OwnedSliceNormalGramContinuity
open VPSP.P2NSRSNormalGramBase
open VPSP.N1GenericActualZeroSliceGqCharge20260925
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellLocalTangentArea20260926
open VPSP.N2SelectedZeroSectionIntrinsicGqDensity20260926

noncomputable section

/-- The selected zero-section density is the true IFT inverse-tangent metric
Jacobian at every tangent coordinate, even outside the selected image. -/
theorem selectedZeroSectionAreaDensity_eq_inverseTangentMetricJacobian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker) :
    selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t =
      inverseTangentSliceMetricJacobian data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) t := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hf : (fun u => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, u))) = inverseTangentSlice data hclean x := by
    funext u
    exact selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
      data hclean howner hnonescape hne i u
  unfold selectedZeroSectionAreaDensity inverseTangentSliceMetricJacobian
  simpa only [x, p0] using congrArg
    (fun f => (fderiv ℝ f t).toLinearMap.normDet) hf

/-- On one genuinely owned open tangent ball the actual N1 tangent Jacobian
is exactly the actual selected zero-section area density. -/
theorem exists_owned_ball_actualTangentJacobian_eq_selectedAreaDensity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∀ t ∈ ball p0.snd r,
      actualZeroSlice data hclean x t =
        selectedCellEuclideanInverse data hclean howner hnonescape hne i
          (WithLp.toLp 2 (p0.fst, t)) ∧
      normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) =
        selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨r, hr, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hselected := selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
    data hclean howner hnonescape hne i t
  have hmetric := selectedZeroSectionAreaDensity_eq_inverseTangentMetricJacobian
    data hclean howner hnonescape hne i t
  exact ⟨(hD t ht).1.trans hselected.symm, (hD t ht).2.2.trans hmetric.symm⟩

/-- Exact N1 principal density on that same local selected section. No
frozen base Jacobian or normal Gram is substituted. -/
theorem exists_owned_ball_principal_eq_selected_liveGram_density
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∀ t ∈ ball p0.snd r,
      actualZeroSlicePrincipalChargeIntegrand data hclean x t =
        ENNReal.ofReal
          (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
        ENNReal.ofReal (data.gaussianWeight (f t) / data.normalGram (f t)) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨r, hr, hJ⟩ := exists_owned_ball_actualTangentJacobian_eq_selectedAreaDensity
    data hclean howner hnonescape hne i
  refine ⟨r, hr, ?_⟩
  intro t ht
  obtain ⟨hzero, hmetric⟩ := hJ t ht
  change ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) *
      ENNReal.ofReal (data.gaussianWeight (actualZeroSlice data hclean x t) /
        data.normalGram (actualZeroSlice data hclean x t)) = _
  rw [hzero, hmetric]

/-- A lower bound on the live normal Gram gives the explicit missing
coefficient `K = 1/c`. The tangent distortion itself has coefficient one. -/
theorem exists_owned_ball_principal_le_invGramFloor_mul_selectedGaussianArea
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∀ t ∈ ball p0.snd r, ∀ c : ℝ, 0 < c → c ≤ data.normalGram (f t) →
      actualZeroSlicePrincipalChargeIntegrand data hclean x t ≤
        ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal
            (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
            ENNReal.ofReal (data.gaussianWeight (f t))) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨r, hr, hprincipal⟩ := exists_owned_ball_principal_eq_selected_liveGram_density
    data hclean howner hnonescape hne i
  refine ⟨r, hr, ?_⟩
  intro t ht c hc hfloor
  have hgauss : 0 ≤ data.gaussianWeight (f t) := by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact (Real.exp_pos _).le
  have hden : 0 < data.normalGram (f t) := hc.trans_le hfloor
  have hinv : (data.normalGram (f t))⁻¹ ≤ c⁻¹ :=
    (inv_le_inv₀ hden hc).2 hfloor
  have hratio : data.gaussianWeight (f t) / data.normalGram (f t) ≤
      c⁻¹ * data.gaussianWeight (f t) := by
    rw [div_eq_mul_inv]
    calc
      data.gaussianWeight (f t) * (data.normalGram (f t))⁻¹ ≤
          data.gaussianWeight (f t) * c⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hgauss
      _ = c⁻¹ * data.gaussianWeight (f t) := mul_comm _ _
  have hratioENN : ENNReal.ofReal
      (data.gaussianWeight (f t) / data.normalGram (f t)) ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (data.gaussianWeight (f t)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    exact ENNReal.ofReal_le_ofReal hratio
  calc
    actualZeroSlicePrincipalChargeIntegrand data hclean x t =
      ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
      ENNReal.ofReal (data.gaussianWeight (f t) / data.normalGram (f t)) :=
        hprincipal t ht
    _ ≤ ENNReal.ofReal
        (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
          (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (data.gaussianWeight (f t))) := by
            gcongr
    _ = _ := by ac_rfl

/-- The local inverse normal Gram factor is derived from F-side ownership
and continuity. No caller-supplied `hprincipal` or Gram floor is used. -/
theorem exists_owned_ball_principal_le_explicit_selectedGaussianArea
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    ∃ r > 0, ∃ c > 0, ∀ t ∈ ball p0.snd r,
      c ≤ data.normalGram (f t) ∧
      actualZeroSlicePrincipalChargeIntegrand data hclean x t ≤
        ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal
            (selectedZeroSectionAreaDensity data hclean howner hnonescape hne i t) *
            ENNReal.ofReal (data.gaussianWeight (f t))) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨rP, hrP, hP⟩ := exists_owned_ball_principal_le_invGramFloor_mul_selectedGaussianArea
    data hclean howner hnonescape hne i
  obtain ⟨rN, hrN, howned, _, hcont, _⟩ :=
    exists_owned_inverseSlice_normalGram_continuous_ball data hclean howner α
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at howned hcont
  have hbaseMem : p0.snd ∈ ball p0.snd rN := mem_ball_self hrN
  have hgram0 : 0 < data.normalGram (inverseTangentSlice data hclean x p0.snd) :=
    normalGram_pos_on_stratum data α (howned p0.snd hbaseMem)
  let c := data.normalGram (inverseTangentSlice data hclean x p0.snd) / 2
  have hc : 0 < c := half_pos hgram0
  have hcontAt : ContinuousAt
      (fun u => data.normalGram (inverseTangentSlice data hclean x u)) p0.snd :=
    (hcont p0.snd hbaseMem).continuousAt (isOpen_ball.mem_nhds hbaseMem)
  have hnear : ∀ᶠ u in 𝓝 p0.snd,
      c < data.normalGram (inverseTangentSlice data hclean x u) :=
    hcontAt.eventually (lt_mem_nhds (half_lt_self hgram0))
  obtain ⟨rG, hrG, hballG⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min rP (min rN rG)
  have hr : 0 < r := lt_min hrP (lt_min hrN hrG)
  refine ⟨r, hr, c, hc, ?_⟩
  intro t ht
  have htP : t ∈ ball p0.snd rP :=
    ball_subset_ball (min_le_left _ _) ht
  have htG : t ∈ ball p0.snd rG :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht
  have hfloor : c ≤ data.normalGram (f t) := by
    have hf := selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice
      data hclean howner hnonescape hne i t
    change c ≤ data.normalGram (selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t)))
    rw [hf]
    exact (hballG htG).le
  exact ⟨hfloor, hP t htP c hc hfloor⟩

end
end VPSP.N1N2SelectedPrincipalExactGeometry20260927

#print axioms VPSP.N1N2SelectedPrincipalExactGeometry20260927.selectedZeroSectionAreaDensity_eq_inverseTangentMetricJacobian
#print axioms VPSP.N1N2SelectedPrincipalExactGeometry20260927.exists_owned_ball_actualTangentJacobian_eq_selectedAreaDensity
#print axioms VPSP.N1N2SelectedPrincipalExactGeometry20260927.exists_owned_ball_principal_eq_selected_liveGram_density

#print axioms VPSP.N1N2SelectedPrincipalExactGeometry20260927.exists_owned_ball_principal_le_invGramFloor_mul_selectedGaussianArea

#print axioms VPSP.N1N2SelectedPrincipalExactGeometry20260927.exists_owned_ball_principal_le_explicit_selectedGaussianArea
