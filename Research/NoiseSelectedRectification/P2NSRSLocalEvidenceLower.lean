import Research.NoiseSelectedRectification.P2NSRSInverseDensityFloor
import Research.NoiseSelectedRectification.P2RectangleGaussianLower

namespace VPSP.P2NSRSLocalEvidenceLower

open Set Filter Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseCOV
open VPSP.P2NSRSEuclideanLocalGaussianCOV VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSInverseResidualUpper VPSP.P2NSRSInverseDensityFloor
open VPSP.P2RectangleGaussianLower

noncomputable section

theorem mem_closedBall_of_coordinate_bounds
    {A T : Type*} [NormedAddCommGroup A] [NormedAddCommGroup T]
    (p0 p : WithLp 2 (A × T)) {r : ℝ} (hr : 0 ≤ r)
    (ha : dist p.fst p0.fst ≤ r / 2) (ht : dist p.snd p0.snd ≤ r / 2) :
    p ∈ Metric.closedBall p0 r := by
  rw [Metric.mem_closedBall, WithLp.prod_dist_eq_of_L2]
  apply (Real.sqrt_le_left hr).mpr
  have h1 := (sq_le_sq₀ (dist_nonneg : 0 ≤ dist p.fst p0.fst) (div_nonneg hr (by norm_num))).mpr ha
  have h2 := (sq_le_sq₀ (dist_nonneg : 0 ≤ dist p.snd p0.snd) (div_nonneg hr (by norm_num))).mpr ht
  nlinarith [sq_nonneg r]

/-- At any actual stratum point, the rank-order positive local evidence
floor follows from clean geometry, ownership and a compatible prior. -/
theorem exists_actualCell_mass_ge_noise_pow_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        c * epsilon ^ data.normalRank x ≤
          ∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) ''
              Metric.closedBall (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) x x) r,
            residualGaussianLikelihood data epsilon z ∂mu := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  obtain ⟨_, r0, hr0, _hcompact, _hmeas, _hlip, htarget, hcell, _hcov⟩ :=
    exists_compact_owned_euclideanLocalInverseCOVCell data hclean howner alpha hx eRaw.symm
  obtain ⟨rL, hrL, L, hL⟩ := exists_pos_radius_gaussianLikelihood_lower data hclean howner alpha hx
  obtain ⟨rA, hrA, cA, hcA, hA⟩ := exists_pos_radius_liveDensity_lower hclean howner prior alpha hx
  let r := min r0 (min rL rA)
  have hr : 0 < r := lt_min hr0 (lt_min hrL hrA)
  have hs0 : Metric.closedBall p0 r ⊆ Metric.closedBall p0 r0 :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsL : Metric.closedBall p0 r ⊆ Metric.closedBall p0 rL :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have hsA : Metric.closedBall p0 r ⊆ Metric.closedBall p0 rA :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  let C := Metric.closedBall p0 r
  let S := e ⁻¹' C
  let R := eRaw ⁻¹' (Metric.closedBall p0.fst (r / 2) ×ˢ Metric.closedBall p0.snd (r / 2))
  have hC : IsCompact C := isCompact_closedBall _ _
  have hS : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr hC
  have hRS : R ⊆ S := by
    intro w hw
    exact mem_closedBall_of_coordinate_bounds p0 (e w) hr.le hw.1 hw.2
  have hfst : p0.fst = derivativeRangeProjection (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  obtain ⟨cG, hcG, hG⟩ := exists_rectangleGaussian_integral_ge_noise_pow
    eRaw p0.fst p0.snd (half_pos hr) L.coe_nonneg
  refine ⟨r, hr, cA * cG, mul_pos hcA hcG, r / 2, half_pos hr, ?_⟩
  intro epsilon hepsilon hepsilon0
  let G : NSRSAmbient d → ℝ := fun w =>
    Real.exp (-((L : ℝ) * ‖(e w).fst - p0.fst‖) ^ 2 / (2 * epsilon ^ 2))
  let A : NSRSAmbient d → ℝ := fun w =>
    |(fderiv ℝ phi w).det| * (prior.normalizingConstant * data.gaussianWeight (Xi (e w)))
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hGint : IntegrableOn G S volume := hGc.continuousOn.integrableOn_compact hS
  have hbig : (∫ w in R, G w) ≤ ∫ w in S, G w :=
    setIntegral_mono_set hGint (Eventually.of_forall (fun _ => Real.exp_nonneg _))
      (Eventually.of_forall hRS)
  have hsmall : cG * epsilon ^ data.normalRank x ≤ ∫ w in R, G w :=
    hG epsilon hepsilon hepsilon0
  have hInt := integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    hclean prior x C hC (fun p hp => (hcell p (hs0 hp)).2.1) epsilon
  have hmono : cA * (∫ w in S, G w) ≤
      ∫ w in S, A w * residualGaussianLikelihood data epsilon (Xi (e w)) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hGint.const_mul cA)
      (show IntegrableOn (fun w => A w * residualGaussianLikelihood data epsilon (Xi (e w))) S volume by
        simpa [A, phi, S, Xi, e, mul_assoc] using hInt)
    filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
    have ha : cA ≤ A w := by
      have hh : cA ≤ |(fderiv ℝ phi (e.symm (e w))).det| *
          (prior.normalizingConstant * data.gaussianWeight (Xi (e w))) := hA (e w) (hsA hw)
      simpa only [A, ContinuousLinearEquiv.symm_apply_apply] using hh
    have hg : G w ≤ residualGaussianLikelihood data epsilon (Xi (e w)) := by
      simpa only [G, hfst] using hL (e w) (hsL hw) epsilon hepsilon
    exact (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hg (hcA.le.trans ha))
  rw [integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC.measurableSet (hs0.trans htarget)
    (fun p hp => (hcell p (hs0 hp)).1) (fun p hp => (hcell p (hs0 hp)).2.1) epsilon]
  have hfinal := (mul_le_mul_of_nonneg_left (hsmall.trans hbig) hcA.le).trans hmono
  simpa [A, phi, S, Xi, e, mul_assoc] using hfinal

/-- The actual full evidence inherits the derived rank-order local floor.
In particular, finite-noise normalization is not the source of this lower
asymptotic order; the positive geometric cell supplies it. -/
theorem exists_fullEvidence_ge_noise_pow_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ c : ℝ, 0 < c ∧ ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        c * epsilon ^ data.normalRank x ≤
          ∫ z, residualGaussianLikelihood data epsilon z ∂mu := by
  obtain ⟨r, hr, c, hc, epsilon0, hepsilon0, hlocal⟩ :=
    exists_actualCell_mass_ge_noise_pow_rank hclean howner prior alpha hx
  refine ⟨c, hc, epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon hsmall
  have hint : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  exact (hlocal epsilon hepsilon hsmall).trans
    (setIntegral_le_integral hint (Eventually.of_forall (fun _ => Real.exp_nonneg _)))

/-- A nonempty literal fibre has an attained minimum derivative rank, and
its full evidence has the corresponding positive lower order. This selects
the exponent from F itself, without a supplied minimum-rank point. -/
theorem exists_minimumRank_fullEvidence_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) :
    ∃ q : ℕ,
      (∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = q) ∧
      (∀ alpha x, x ∈ data.stratum alpha → q ≤ data.normalRank x) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
          c * epsilon ^ q ≤ ∫ z, residualGaussianLikelihood data epsilon z ∂mu := by
  classical
  obtain ⟨z, hz⟩ := hne
  rw [data.zeroFibre_eq_iUnion] at hz
  obtain ⟨alpha0, hz⟩ := mem_iUnion.mp hz
  have hex : ∃ k : ℕ, ∃ alpha x, x ∈ data.stratum alpha ∧ data.normalRank x = k :=
    ⟨data.normalRank z, alpha0, z, hz, rfl⟩
  let q := Nat.find hex
  obtain ⟨alpha, x, hx, hq⟩ := Nat.find_spec hex
  refine ⟨q, ⟨alpha, x, hx, hq⟩, ?_, ?_⟩
  · intro beta y hy
    exact Nat.find_min' hex ⟨beta, y, hy, rfl⟩
  · simpa only [hq] using exists_fullEvidence_ge_noise_pow_rank hclean howner prior alpha hx

end
end VPSP.P2NSRSLocalEvidenceLower

#print axioms VPSP.P2NSRSLocalEvidenceLower.exists_actualCell_mass_ge_noise_pow_rank

#print axioms VPSP.P2NSRSLocalEvidenceLower.exists_fullEvidence_ge_noise_pow_rank

#print axioms VPSP.P2NSRSLocalEvidenceLower.exists_minimumRank_fullEvidence_floor
