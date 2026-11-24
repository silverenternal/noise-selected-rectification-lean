import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926
import Research.NoiseSelectedRectification.N2DisjointifyFiniteSourceHead20260926
import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! One-time physical charge of a countable selected incidence union in a
common normal/tangent product frame. The normal small-ball estimate is a
separate Jacobian/density input; it is not inferred from `G_q`. -/

namespace VPSP.N2GenericCommonFrameIncidenceCharge20260927

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2DisjointifyFiniteSourceHead20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1EnergyGapComplement

noncomputable section

variable {A T : Type*} [MetricSpace A] [MetricSpace T]

/-- The single countable physical incidence union of the same least-index
selected cells. -/
def commonFrameIncidenceTube (U : ℕ → Set (A × T))
    (Z : ℕ → Set (A × T)) (N : ℕ) (radius : ℝ) : Set (A × T) :=
  ⋃ n ∈ {n : ℕ | N ≤ n},
    disjointifyCover U n ∩ Metric.thickening radius (Z n)

/-- Compact-core absorption and disjoint selection put the entire later
incidence union into one normal strip over the tangent tail. -/
theorem exists_initial_commonFrameIncidenceTube_subset_productTail
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzero : ∀ n q, q ∈ Z n → q.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (K : Set T) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ radius : ℝ, 0 < radius → radius < delta →
        commonFrameIncidenceTube U Z N radius ⊆
          Metric.ball a0 radius ×ˢ Kᶜ := by
  have hcore : ({a0} : Set A) ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨a, s⟩ ⟨ha, _⟩
    have ha' : a = a0 := by simpa using ha
    subst a
    exact hcover s
  obtain ⟨head, delta, hdelta, htube⟩ :=
    exists_finite_head_uniform_normal_tube U hopen K hK a0 hcore
  let N := head.sup id + 1
  have howned : Metric.ball a0 delta ×ˢ K ⊆
      ⋃ n ∈ Finset.range N, disjointifyCover U n :=
    htube.trans (finite_source_head_subset_selected_prefix U head)
  refine ⟨N, delta, hdelta, ?_⟩
  intro radius hradius hrdelta p hp
  obtain ⟨n, hn, hpair⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨hcell, hnear⟩ := hpair
  have htail : p ∈ ⋃ n ≥ N, disjointifyCover U n :=
    Set.mem_iUnion₂.mpr ⟨n, hn, hcell⟩
  have hnotTube := later_disjoint_cells_avoid_initial_tube
    (disjointifyCover U) (pairwiseDisjoint_disjointifyCover U)
    N (Metric.ball a0 delta ×ˢ K) howned htail
  obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  have hfirst : dist p.1 a0 < radius := by
    have hcoord : dist p.1 q.1 ≤ dist p q := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [hzero n q hq] at hcoord
    exact hcoord.trans_lt hdist
  refine ⟨?_, ?_⟩
  · exact hfirst
  · intro hpK
    exact hnotTube ⟨hfirst.trans hrdelta, hpK⟩

end

/-! A varying cutoff `delta_N` is enough for the eventual Gaussian tail:
choose the head first, then send noise below that head's cutoff. -/
theorem exists_eventual_gaussianTail_of_twoScaleVolumeCharge
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (rho : Ω → ℝ) (hrho : Measurable rho) (hnonneg : ∀ x, 0 ≤ rho x)
    (S : ℕ → Set Ω) (hS : ∀ N, MeasurableSet (S N))
    (q : ℕ)
    (hvolume : ∀ theta : ℝ, 0 < theta →
      ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
        ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
          mu.real (S N ∩ {x | rho x ≤ t}) ≤ theta * t ^ q)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in S N, gaussianLikelihood rho epsilon x ∂mu) /
        epsilon ^ q < eta := by
  let P := powerShellConstant q
  have hP : 0 < P := powerShellConstant_pos q
  let theta := eta / (4 * (P + 1))
  have hden : 0 < 4 * (P + 1) := by positivity
  have htheta : 0 < theta := div_pos heta hden
  obtain ⟨N, delta, hdelta, hvol⟩ := hvolume theta htheta
  have hcoef : P * theta < eta / 2 := by
    have hPbound : P < 2 * (P + 1) := by linarith
    have hmul := mul_lt_mul_of_pos_right hPbound htheta
    have heq : (2 * (P + 1)) * theta = eta / 2 := by
      dsimp [theta]
      field_simp [ne_of_gt hden]
      ring
    linarith
  have htail := rescaled_energyGap_tail_tendsto_zero
    (sq_pos_of_pos (half_pos hdelta)) q
  have htailSmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2)) /
        epsilon ^ q < eta / 2 :=
    htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < eta / 2))
  refine ⟨N, ?_⟩
  filter_upwards [htailSmall, self_mem_nhdsWithin] with
    epsilon htailE hepsilon
  have hbound := restricted_gaussianEvidence_le_power_add_exponential
    mu rho hrho hnonneg (S N) (hS N) hdelta q hvol hepsilon
  have hp : 0 < epsilon ^ q := pow_pos hepsilon q
  calc
    (∫ x in S N, gaussianLikelihood rho epsilon x ∂mu) / epsilon ^ q ≤
        (P * theta * epsilon ^ q +
          Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2))) /
          epsilon ^ q := div_le_div_of_nonneg_right hbound hp.le
    _ = P * theta +
          Real.exp (-(delta / 2) ^ 2 / (2 * epsilon ^ 2)) /
            epsilon ^ q := by field_simp [hp.ne']
    _ < eta := by linarith

variable {A T : Type*} [MetricSpace A] [MeasurableSpace A]
  [MetricSpace T] [MeasurableSpace T]

/-- A physical Jacobian/density ceiling transfers a reference normal-ball
power bound to the actual normal marginal. This is the exact analytic input
needed by the one-time incidence charge; it is separate from `G_q`. -/
theorem normal_ball_power_le_of_measure_domination
    (a0 : A) (normal reference : Measure A)
    (q : ℕ) (M V : ℝ) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hdom : normal ≤ ENNReal.ofReal M • reference)
    (hreference : ∀ radius : ℝ, 0 < radius →
      reference (Metric.ball a0 radius) ≤
        ENNReal.ofReal (V * radius ^ q))
    (radius : ℝ) (hradius : 0 < radius) :
    normal (Metric.ball a0 radius) ≤
      ENNReal.ofReal ((M * V) * radius ^ q) := by
  have hmul : 0 ≤ V * radius ^ q :=
    mul_nonneg hV (pow_nonneg hradius.le _)
  calc
    normal (Metric.ball a0 radius) ≤
        (ENNReal.ofReal M • reference) (Metric.ball a0 radius) := hdom _
    _ = ENNReal.ofReal M * reference (Metric.ball a0 radius) := by
      simp only [Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (V * radius ^ q) :=
      mul_le_mul_right (hreference radius hradius) _
    _ = ENNReal.ofReal ((M * V) * radius ^ q) := by
      rw [← ENNReal.ofReal_mul hM]
      congr 1
      ring

/-- A verified normal small-ball/Jacobian bound and tight tangent measure
give arbitrarily small one-time rank-`q` charge of the exact physical union.
There is no per-cell sum and no use of an intrinsic `G_q` coefficient. -/
theorem exists_initial_commonFrameIncidenceTube_small_power_charge
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzero : ∀ n q, q ∈ Z n → q.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (normal : Measure A) (tangent : Measure T) [IsFiniteMeasure tangent]
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ radius : ℝ, 0 < radius → radius < delta →
        (normal.prod tangent).real
          (commonFrameIncidenceTube U Z N radius) ≤ eta * radius ^ q := by
  let theta := eta / (D + 1)
  have hden : 0 < D + 1 := by linarith
  have htheta : 0 < theta := div_pos heta hden
  obtain ⟨K, hK, hKmass⟩ := htight theta htheta
  obtain ⟨N, delta, hdelta, hsubset⟩ :=
    exists_initial_commonFrameIncidenceTube_subset_productTail
      U hopen Z a0 hzero hcover K hK
  refine ⟨N, delta, hdelta, ?_⟩
  intro radius hradius hrdelta
  have hbound : (normal.prod tangent)
      (commonFrameIncidenceTube U Z N radius) ≤
      normal (Metric.ball a0 radius) * tangent Kᶜ := by
    calc
      _ ≤ (normal.prod tangent) (Metric.ball a0 radius ×ˢ Kᶜ) :=
        measure_mono (hsubset radius hradius hrdelta)
      _ = _ := by rw [Measure.prod_prod]
  have hmass : (normal.prod tangent)
      (commonFrameIncidenceTube U Z N radius) ≤
      ENNReal.ofReal (D * radius ^ q) * tangent Kᶜ :=
    hbound.trans (mul_le_mul_left (hnormal radius hradius) _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top tangent _)) hmass
  have hnormalReal : 0 ≤ D * radius ^ q :=
    mul_nonneg hD (pow_nonneg hradius.le _)
  have hreal' : (normal.prod tangent).real
      (commonFrameIncidenceTube U Z N radius) ≤
      (D * radius ^ q) * tangent.real Kᶜ := by
    simpa only [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hnormalReal] using hreal
  have hmul : (D * radius ^ q) * tangent.real Kᶜ ≤
      (D * radius ^ q) * theta :=
    mul_le_mul_of_nonneg_left hKmass hnormalReal
  have hcoef : D * theta ≤ eta := by
    have hle : D ≤ D + 1 := by linarith
    calc
      D * theta ≤ (D + 1) * theta :=
        mul_le_mul_of_nonneg_right hle htheta.le
      _ = eta := by
        dsimp [theta]
        field_simp [ne_of_gt hden]
  calc
    (normal.prod tangent).real
        (commonFrameIncidenceTube U Z N radius) ≤
          (D * radius ^ q) * tangent.real Kᶜ := hreal'
    _ ≤ (D * radius ^ q) * theta := hmul
    _ = (D * theta) * radius ^ q := by ring
    _ ≤ eta * radius ^ q :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hradius.le _)

end VPSP.N2GenericCommonFrameIncidenceCharge20260927

#print axioms VPSP.N2GenericCommonFrameIncidenceCharge20260927.exists_initial_commonFrameIncidenceTube_subset_productTail
#print axioms VPSP.N2GenericCommonFrameIncidenceCharge20260927.exists_eventual_gaussianTail_of_twoScaleVolumeCharge
#print axioms VPSP.N2GenericCommonFrameIncidenceCharge20260927.normal_ball_power_le_of_measure_domination
#print axioms VPSP.N2GenericCommonFrameIncidenceCharge20260927.exists_initial_commonFrameIncidenceTube_small_power_charge
