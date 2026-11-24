import Research.NoiseSelectedRectification.N2FlatBallIncidenceLocalization20260927
import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926
import Research.NoiseSelectedRectification.N2DisjointifyFiniteSourceHead20260926

/-! A compact zero-line core is absorbed by a finite initial selected head;
the later physical incidence tube then lies in one normal strip over the
tangent complement. No per-cell charge is summed. -/

namespace VPSP.N2FlatBallOneTimeIncidenceCharge20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2FlatBallIncidenceLocalization20260927
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2DisjointifyFiniteSourceHead20260926
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

private theorem standardGaussianPDF_le_at_zero (a : ℝ) :
    gaussianPDFReal 0 1 a ≤ gaussianPDFReal 0 1 0 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hexp : Real.exp (-a ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
      (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))

/-- The actual one-dimensional standard Gaussian prior has a verified
rank-one normal-strip bound, from its density ceiling at zero. -/
theorem standardGaussian_normalBall_le_four_pdf0_t
    {t : ℝ} (_ht : 0 < t) :
    (gaussianReal 0 1) (Metric.ball (0 : ℝ) (2 * t)) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0 * (4 * t)) := by
  let M : ℝ≥0∞ := ENNReal.ofReal (gaussianPDFReal 0 1 0)
  have hdom : gaussianReal 0 1 ≤ M • (volume : Measure ℝ) := by
    rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
    rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall (fun a =>
      ENNReal.ofReal_mono (standardGaussianPDF_le_at_zero a))
  have hball := hdom (Metric.ball (0 : ℝ) (2 * t))
  have hvol : (volume : Measure ℝ) (Metric.ball (0 : ℝ) (2 * t)) =
      ENNReal.ofReal (4 * t) := by
    rw [Real.volume_ball]
    congr 1
    ring
  calc
    (gaussianReal 0 1) (Metric.ball (0 : ℝ) (2 * t)) ≤
        M * (volume : Measure ℝ) (Metric.ball (0 : ℝ) (2 * t)) := by
      simpa only [Measure.smul_apply, smul_eq_mul] using hball
    _ = ENNReal.ofReal (gaussianPDFReal 0 1 0) * ENNReal.ofReal (4 * t) := by
      rw [hvol]
    _ = ENNReal.ofReal (gaussianPDFReal 0 1 0 * (4 * t)) := by
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 0)]

/-- Every incidence label in the flat model is on the literal zero line. -/
theorem flatPriorOwnerZeroTrace_subset_zeroFibre
    (center radius : ℕ → ℝ) (n : ℕ) :
    flatPriorOwnerZeroTrace center radius n ⊆ flatZeroFibre := by
  intro p hp
  rcases hp with hp | hp
  · exact hp.2
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    obtain ⟨_, hkcell⟩ := mem_iUnion.mp hk
    exact hkcell.2

/-- A compact tangent core covered on the zero line by the source balls has
a positive-thickness tube in an initial head of the *same selected cells*. -/
theorem exists_initial_flatBallCell_head_uniform_normal_tube
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
        ⋃ n ∈ Finset.range N, flatBallCell center radius n := by
  have hopen : ∀ n, IsOpen (flatBallSource center radius n) :=
    fun _ => Metric.isOpen_ball
  have hcore : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆
      ⋃ n, flatBallSource center radius n := by
    rintro ⟨a, s⟩ ⟨ha, _⟩
    have ha' : a = 0 := by simpa using ha
    subst a
    exact hcover s
  obtain ⟨head, δ, hδ, htube⟩ := exists_finite_head_uniform_normal_tube
    (flatBallSource center radius) hopen K hK 0 hcore
  refine ⟨head.sup id + 1, δ, hδ, ?_⟩
  exact htube.trans (finite_source_head_subset_selected_prefix
    (flatBallSource center radius) head)

/-- The full later incidence union has one common physical location: a
thin normal strip over the complement of a compact zero-line core. -/
theorem exists_initial_flatBall_incidenceTube_subset_normalStrip_tangentTail
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        flatBallIncidenceTube center radius N t ⊆
          Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ := by
  obtain ⟨N, δ, hδ, howned⟩ :=
    exists_initial_flatBallCell_head_uniform_normal_tube center radius hcover K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta p hp
  obtain ⟨n, hn, hpair⟩ := mem_iUnion₂.mp hp
  obtain ⟨hcell, hnear⟩ := hpair
  have htail : p ∈ ⋃ n ≥ N, flatBallCell center radius n :=
    mem_iUnion₂.mpr ⟨n, hn, hcell⟩
  have hnotTube := later_disjoint_cells_avoid_initial_tube
    (flatBallCell center radius)
    (pairwiseDisjoint_disjointifyCover (flatBallSource center radius))
    N (Metric.ball (0 : ℝ) δ ×ˢ K) howned htail
  obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  have hqzero : q.1 = 0 :=
    flatPriorOwnerZeroTrace_subset_zeroFibre center radius n hq
  have ha : |p.1| < 2 * t := by
    have hcoord : dist p.1 q.1 ≤ dist p q := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [hqzero] at hcoord
    simpa [Real.dist_eq] using lt_of_le_of_lt hcoord hdist
  refine ⟨?_, ?_⟩
  · simpa [Real.dist_eq] using ha
  · intro hKp
    apply hnotTube
    refine ⟨?_, hKp⟩
    have hδp : |p.1| < δ := lt_trans ha htdelta
    simpa [Real.dist_eq] using hδp

/-- One-time product-measure charge of the exact incidence union. There is
no sum over owner labels; the only remaining factors are the common normal
strip mass and the tangent mass outside one compact zero-line core. -/
theorem exists_initial_flatBall_incidenceTube_measure_le_productStripTail
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (K : Set ℝ) (hK : IsCompact K)
    (μ ν : Measure ℝ) [SFinite ν] :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        (μ.prod ν) (flatBallIncidenceTube center radius N t) ≤
          μ (Metric.ball (0 : ℝ) (2 * t)) * ν Kᶜ := by
  obtain ⟨N, δ, hδ, hsubset⟩ :=
    exists_initial_flatBall_incidenceTube_subset_normalStrip_tangentTail
      center radius hcover K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  calc
    (μ.prod ν) (flatBallIncidenceTube center radius N t) ≤
        (μ.prod ν) (Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ) :=
      measure_mono (hsubset t ht htdelta)
    _ = μ (Metric.ball (0 : ℝ) (2 * t)) * ν Kᶜ := by
      rw [Measure.prod_prod]

/-- With Lebesgue normal volume, the rank-one strip factor is exactly
`4*t`. This verifies the denominator scale instead of assuming it. The
tangent factor can be the standard Gaussian probability measure. -/
theorem exists_initial_flatBall_incidenceTube_realVolume_le_four_t_tangentTail
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (K : Set ℝ) (hK : IsCompact K)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((volume : Measure ℝ).prod ν).real
          (flatBallIncidenceTube center radius N t) ≤
            (4 * t) * ν.real Kᶜ := by
  obtain ⟨N, δ, hδ, hbound⟩ :=
    exists_initial_flatBall_incidenceTube_measure_le_productStripTail
      center radius hcover K hK volume ν
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have hvol : (volume : Measure ℝ) (Metric.ball (0 : ℝ) (2 * t)) =
      ENNReal.ofReal (4 * t) := by
    rw [Real.volume_ball]
    congr 1
    ring
  have hmass := hbound t ht htdelta
  rw [hvol] at hmass
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) hmass
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * t)] using hreal

/-- A finite (in particular Gaussian) tangent measure is tight. Combined
with the exact `4*t` normal Lebesgue strip, the one-time incidence charge
can have an arbitrarily small rank-one coefficient after one finite head. -/
theorem exists_initial_flatBall_incidenceTube_realVolume_le_small_rankOne
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((volume : Measure ℝ).prod ν).real
          (flatBallIncidenceTube center radius N t) ≤ eta * t := by
  have hsmall : 0 < ENNReal.ofReal (eta / 8) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ν))
      (ENNReal.ofReal (eta / 8)) hsmall
  have hmass : ν Kᶜ ≤ ENNReal.ofReal (eta / 8) := by
    simpa using hKmass ν rfl
  have hreal : ν.real Kᶜ ≤ eta / 8 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ eta / 8)] using h
  obtain ⟨N, δ, hδ, hbound⟩ :=
    exists_initial_flatBall_incidenceTube_realVolume_le_four_t_tangentTail
      center radius hcover K hK ν
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have h := hbound t ht htdelta
  have hmul : 4 * t * ν.real Kᶜ ≤ 4 * t * (eta / 8) :=
    mul_le_mul_of_nonneg_left hreal (by positivity)
  calc
    ((volume : Measure ℝ).prod ν).real
        (flatBallIncidenceTube center radius N t) ≤ 4 * t * ν.real Kᶜ := h
    _ ≤ 4 * t * (eta / 8) := hmul
    _ ≤ eta * t := by nlinarith

/-- The same exact physical tube charge under a genuine standard Gaussian
normal prior, with its normal density ceiling proved above. -/
theorem exists_initial_flatBall_incidenceTube_gaussianNormal_le_tangentTail
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    (K : Set ℝ) (hK : IsCompact K)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod ν).real
          (flatBallIncidenceTube center radius N t) ≤
            (gaussianPDFReal 0 1 0 * (4 * t)) * ν.real Kᶜ := by
  obtain ⟨N, δ, hδ, hbound⟩ :=
    exists_initial_flatBall_incidenceTube_measure_le_productStripTail
      center radius hcover K hK (gaussianReal 0 1) ν
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have hnormal := standardGaussian_normalBall_le_four_pdf0_t ht
  have hmass : ((gaussianReal 0 1).prod ν)
      (flatBallIncidenceTube center radius N t) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0 * (4 * t)) * ν Kᶜ := by
    exact (hbound t ht htdelta).trans
      (by simpa only [mul_comm] using (mul_le_mul_right hnormal (ν Kᶜ)))
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) hmass
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
      (by positivity : 0 ≤ 4 * t))] using hreal

/-- Both physical coordinates carry the standard Gaussian prior. Compact
zero-line Gaussian cores and the verified normal density ceiling give an
arbitrarily small *one-time* rank-one incidence coefficient. -/
theorem exists_initial_flatBall_incidenceTube_standardGaussian_le_small_rankOne
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (flatBallIncidenceTube center radius N t) ≤ eta * t := by
  let M := gaussianPDFReal 0 1 0
  have hM : 0 ≤ M := gaussianPDFReal_nonneg 0 1 0
  let θ := eta / (8 * (M + 1))
  have hden : 0 < 8 * (M + 1) := by positivity
  have hθ : 0 < θ := div_pos heta hden
  have hcoef : M * 4 * θ ≤ eta := by
    have hnum : M * 4 ≤ 8 * (M + 1) := by nlinarith [hM]
    calc
      M * 4 * θ ≤ (8 * (M + 1)) * θ :=
        mul_le_mul_of_nonneg_right hnum hθ.le
      _ = eta := by
        dsimp [θ]
        field_simp [ne_of_gt hden]
  have hsmall : 0 < ENNReal.ofReal θ := ENNReal.ofReal_pos.mpr hθ
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
      (ENNReal.ofReal θ) hsmall
  have hmass : (gaussianReal 0 1) Kᶜ ≤ ENNReal.ofReal θ := by
    simpa using hKmass (gaussianReal 0 1) rfl
  have hreal : (gaussianReal 0 1).real Kᶜ ≤ θ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [Measure.real, ENNReal.toReal_ofReal hθ.le] using h
  obtain ⟨N, δ, hδ, hbound⟩ :=
    exists_initial_flatBall_incidenceTube_gaussianNormal_le_tangentTail
      center radius hcover K hK (gaussianReal 0 1)
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have h := hbound t ht htdelta
  have hmul : (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ ≤
      (M * (4 * t)) * θ :=
    mul_le_mul_of_nonneg_left hreal (mul_nonneg hM (by positivity))
  calc
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        (flatBallIncidenceTube center radius N t) ≤
          (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ := h
    _ ≤ (M * (4 * t)) * θ := hmul
    _ = (M * 4 * θ) * t := by ring
    _ ≤ eta * t := mul_le_mul_of_nonneg_right hcoef ht.le

end
end VPSP.N2FlatBallOneTimeIncidenceCharge20260927

#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.flatPriorOwnerZeroTrace_subset_zeroFibre
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBallCell_head_uniform_normal_tube
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_subset_normalStrip_tangentTail
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_measure_le_productStripTail
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_realVolume_le_four_t_tangentTail
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_realVolume_le_small_rankOne
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.standardGaussian_normalBall_le_four_pdf0_t
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_gaussianNormal_le_tangentTail
#print axioms VPSP.N2FlatBallOneTimeIncidenceCharge20260927.exists_initial_flatBall_incidenceTube_standardGaussian_le_small_rankOne
