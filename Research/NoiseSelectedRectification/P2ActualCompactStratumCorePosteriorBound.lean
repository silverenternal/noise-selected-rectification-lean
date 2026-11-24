import Research.NoiseSelectedRectification.P2ActualCompactStratumCoreMass
import Research.NoiseSelectedRectification.P2NSRSFiniteHeadPosteriorSuppression

/-!
# Normalized compact-stratum core bound

A finite literal compact-core cover controls its actual posterior mass once a
same-rank literal stratum point supplies the genuine full-evidence floor.
This is only a normalization bridge for the core itself.  It does not assert
that the local rectangles reassemble an ambient compact set.
-/

namespace VPSP.P2ActualCompactStratumCorePosteriorBound

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2ActualCompactStratumCoreMass VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility

noncomputable section

/-- A compact literal core of constant normal rank has an actual normalized
posterior bound.  The denominator is the genuine full evidence, with its
positive `epsilon^q` floor obtained at the explicitly supplied same-rank
stratum point.  Rectangle overlap remains in the finite charge sum. -/
theorem exists_finset_actualPhysicalChargeRectangles_eventually_core_posterior_le_sum_div
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) (q : ℕ)
    (hrank : ∀ x ∈ K, data.normalRank x = q)
    (hintegrable : ∀ epsilon : ℝ,
      Integrable (residualGaussianLikelihood data epsilon) mu)
    (floorAlpha : ι) (floorPoint : NSRSAmbient d)
    (hfloorPoint : floorPoint ∈ data.stratum floorAlpha)
    (hfloorRank : data.normalRank floorPoint = q) :
    ∃ R : K → Set (NSRSAmbient d), ∃ t : Finset K, ∃ charge : K → ℝ,
      (∀ y, MeasurableSet (R y)) ∧
      (∀ y, 0 < charge y) ∧
      K ⊆ ⋃ y ∈ (t : Set K), R y ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          (residualPosteriorMeasure data mu epsilon K).toReal ≤
            (∑ y ∈ t, (2 * Real.pi) ^ ((q : ℝ) / 2) * (2 * charge y)) / c := by
  obtain ⟨R, t, charge, hRmeas, hcharge, hcover, hcore⟩ :=
    exists_finset_actualPhysicalChargeRectangles_eventually_core_mass_le_sum
      hclean howner prior alpha K hcompact hK q hrank hintegrable
  obtain ⟨c, hc, epsilon0, hepsilon0, hfloor⟩ :=
    exists_fullEvidence_ge_noise_pow_rank hclean howner prior floorAlpha hfloorPoint
  refine ⟨R, t, charge, hRmeas, hcharge, hcover, c, hc, ?_⟩
  filter_upwards [hcore, Ioc_mem_nhdsGT hepsilon0] with epsilon hcoreE hepsilon
  have hpow : 0 < epsilon ^ q := pow_pos hepsilon.1 _
  have hfloorE : c * epsilon ^ q ≤
      ∫ z, residualGaussianLikelihood data epsilon z ∂mu := by
    simpa only [hfloorRank] using hfloor epsilon hepsilon.1 hepsilon.2
  have hnum : 0 ≤ ∫ z in K, residualGaussianLikelihood data epsilon z ∂mu :=
    integral_nonneg fun _ => Real.exp_nonneg _
  rw [residualPosteriorMeasure_toReal_apply data hclean mu K hcompact.measurableSet
    hepsilon.1]
  calc
    (∫ z in K, residualGaussianLikelihood data epsilon z ∂mu) /
        (∫ z, residualGaussianLikelihood data epsilon z ∂mu) ≤
      (∫ z in K, residualGaussianLikelihood data epsilon z ∂mu) /
        (c * epsilon ^ q) :=
      div_le_div_of_nonneg_left hnum (mul_pos hc hpow) hfloorE
    _ = ((∫ z in K, residualGaussianLikelihood data epsilon z ∂mu) /
        epsilon ^ q) / c := by rw [div_div, mul_comm c]
    _ ≤ (∑ y ∈ t, (2 * Real.pi) ^ ((q : ℝ) / 2) * (2 * charge y)) / c :=
      div_le_div_of_nonneg_right hcoreE hc.le

end
end VPSP.P2ActualCompactStratumCorePosteriorBound

#print axioms VPSP.P2ActualCompactStratumCorePosteriorBound.exists_finset_actualPhysicalChargeRectangles_eventually_core_posterior_le_sum_div
