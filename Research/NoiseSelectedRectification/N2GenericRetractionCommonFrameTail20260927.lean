import Research.NoiseSelectedRectification.N2GenericCommonFrameIncidenceCharge20260927
import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.N2CanonicalSelectedBoundaryOwner20260927

/-! A common-frame N1/N2 interface: source-preserving quantitative retraction,
least-index ownership, one-time normal/tangent incidence charge, and the
actual Gaussian tail are composed without identifying intrinsic `G_q` with a
physical likelihood coefficient. -/

namespace VPSP.N2GenericRetractionCommonFrameTail20260927

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

variable {A T : Type*} [MetricSpace A] [MeasurableSpace A]
  [MetricSpace T] [MeasurableSpace T]

/-- Zero-section incidence for the original least-index allocation. -/
def commonFrameOwnerZeroTrace (U : ℕ → Set (A × T)) (a0 : A)
    (n : ℕ) : Set (A × T) :=
  (disjointifyCover U n ∩ {p | p.1 = a0}) ∪
    ⋃ k ∈ (Finset.range n : Set ℕ),
      disjointifyCover U k ∩ {p | p.1 = a0}

theorem commonFrameOwnerZeroTrace_first_eq
    (U : ℕ → Set (A × T)) (a0 : A) (n : ℕ)
    {p : A × T} (hp : p ∈ commonFrameOwnerZeroTrace U a0 n) :
    p.1 = a0 := by
  rcases hp with hp | hp
  · exact hp.2
  · obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hp
    exact hk.2

/-- Source preservation plus zero-section landing supplies incidence on
the same cell or an earlier original owner; no replacement cover is used. -/
theorem source_preserving_projection_mem_ownerZeroTrace
    (U : ℕ → Set (A × T)) (a0 : A)
    (projection : A × T → A × T)
    (hsource : ∀ n p, p ∈ disjointifyCover U n → projection p ∈ U n)
    (hzero : ∀ n p, p ∈ disjointifyCover U n →
      (projection p).1 = a0)
    (n : ℕ) {p : A × T} (hp : p ∈ disjointifyCover U n) :
    projection p ∈ commonFrameOwnerZeroTrace U a0 n := by
  let v := projection p
  by_cases hv : v ∈ disjointifyCover U n
  · exact Or.inl ⟨hv, hzero n p hp⟩
  · obtain ⟨k, hk, hcell⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell U n
        (hsource n p hp) hv
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr hk, ⟨hcell, hzero n p hp⟩⟩)

/-- The retraction puts every selected low-residual tail point into the
same-index or earlier-owner incidence union, with one fixed scale factor. -/
theorem selected_sublevel_subset_commonFrameIncidenceTube
    (U : ℕ → Set (A × T)) (Z : ℕ → Set (A × T))
    (projection : A × T → A × T) (rho : A × T → ℝ)
    (hincidence : ∀ n p, p ∈ disjointifyCover U n → projection p ∈ Z n)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n p, p ∈ disjointifyCover U n →
      dist p (projection p) ≤ kappa * rho p)
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    allocatedTail (disjointifyCover U) N ∩ {p | rho p ≤ t} ⊆
      commonFrameIncidenceTube U Z N ((kappa + 1) * t) := by
  intro p hp
  obtain ⟨n, hn, hpCell⟩ := Set.mem_iUnion₂.mp hp.1
  apply Set.mem_iUnion₂.mpr
  refine ⟨n, hn, hpCell, ?_⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨projection p, hincidence n p hpCell, ?_⟩
  have hle : kappa * rho p ≤ kappa * t :=
    mul_le_mul_of_nonneg_left hp.2 hkappa
  have hlt : kappa * t < (kappa + 1) * t := by nlinarith
  exact (hdist n p hpCell).trans_lt (hle.trans_lt hlt)

/-- The one-time incidence estimate gives the exact selected physical tail
sublevel power bound. The cutoff can depend on the chosen head. -/
theorem exists_selected_sublevel_small_power_charge
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzero : ∀ n p, p ∈ Z n → p.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (projection : A × T → A × T) (rho : A × T → ℝ)
    (hincidence : ∀ n p, p ∈ disjointifyCover U n → projection p ∈ Z n)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n p, p ∈ disjointifyCover U n →
      dist p (projection p) ≤ kappa * rho p)
    (normal : Measure A) (tangent : Measure T) [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    [IsFiniteMeasure (normal.prod tangent)]
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
        (normal.prod tangent).real
          (allocatedTail (disjointifyCover U) N ∩ {p | rho p ≤ t}) ≤
            eta * t ^ q := by
  have hfactor : 0 < (kappa + 1) ^ q := pow_pos (by linarith) q
  let theta := eta / ((kappa + 1) ^ q)
  have htheta : 0 < theta := div_pos heta hfactor
  obtain ⟨N, radiusCutoff, hcutoff, hcharge⟩ :=
    exists_initial_commonFrameIncidenceTube_small_power_charge
      U hopen Z a0 hzero hcover normal tangent q D hD hnormal htight htheta
  let delta := radiusCutoff / (kappa + 1)
  have hdelta : 0 < delta := div_pos hcutoff (by linarith)
  refine ⟨N, delta, hdelta, ?_⟩
  intro t ht htcut
  have hrpos : 0 < (kappa + 1) * t := mul_pos (by linarith) ht
  have hrlt : (kappa + 1) * t < radiusCutoff := by
    dsimp [delta] at htcut
    have hmul := mul_le_mul_of_nonneg_left htcut (by linarith : 0 ≤ kappa + 1)
    have heq : (kappa + 1) * (radiusCutoff / (kappa + 1) / 2) =
        radiusCutoff / 2 := by field_simp [ne_of_gt (by linarith : 0 < kappa + 1)]
    rw [heq] at hmul
    linarith
  have hmono : (normal.prod tangent).real
      (allocatedTail (disjointifyCover U) N ∩ {p | rho p ≤ t}) ≤
      (normal.prod tangent).real
        (commonFrameIncidenceTube U Z N ((kappa + 1) * t)) :=
    measureReal_mono
      (selected_sublevel_subset_commonFrameIncidenceTube
        U Z projection rho hincidence hkappa hdist N ht)
      (measure_ne_top (normal.prod tangent) _)
  have hbound := hcharge ((kappa + 1) * t) hrpos hrlt
  calc
    (normal.prod tangent).real
        (allocatedTail (disjointifyCover U) N ∩ {p | rho p ≤ t}) ≤
      (normal.prod tangent).real
        (commonFrameIncidenceTube U Z N ((kappa + 1) * t)) := hmono
    _ ≤ theta * ((kappa + 1) * t) ^ q := hbound
    _ = eta * t ^ q := by
      rw [mul_pow]
      dsimp [theta]
      field_simp [ne_of_gt hfactor]

/-- Under a verified common physical frame and normal marginal bound, the
actual selected Gaussian likelihood tail is negligible at rank `q`. -/
theorem exists_eventual_selected_gaussian_tail_of_commonFrame_retraction
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (hcell : ∀ n, MeasurableSet (disjointifyCover U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzero : ∀ n p, p ∈ Z n → p.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (projection : A × T → A × T) (rho : A × T → ℝ)
    (hrho : Measurable rho) (hnonneg : ∀ p, 0 ≤ rho p)
    (hincidence : ∀ n p, p ∈ disjointifyCover U n → projection p ∈ Z n)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n p, p ∈ disjointifyCover U n →
      dist p (projection p) ≤ kappa * rho p)
    (normal : Measure A) (tangent : Measure T)
    [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    [IsFiniteMeasure (normal.prod tangent)] [IsProbabilityMeasure (normal.prod tangent)]
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (disjointifyCover U) N,
        gaussianLikelihood rho epsilon p ∂(normal.prod tangent)) /
          epsilon ^ q < eta := by
  apply exists_eventual_gaussianTail_of_twoScaleVolumeCharge
    (normal.prod tangent) rho hrho hnonneg
    (allocatedTail (disjointifyCover U))
    (fun N => measurableSet_allocatedTail (disjointifyCover U) hcell N) q
  · intro theta htheta
    exact exists_selected_sublevel_small_power_charge U hopen Z a0 hzero
      hcover projection rho hincidence hkappa hdist normal tangent q D hD
      hnormal htight htheta
  · exact heta

/-- Direct source-preserving retraction interface for a common-frame
physical prior. It uses the original selected cells and charges their union
once before the Gaussian shell estimate. -/
theorem exists_eventual_selected_gaussian_tail_of_source_retraction
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (hcell : ∀ n, MeasurableSet (disjointifyCover U n))
    (a0 : A) (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (projection : A × T → A × T) (rho : A × T → ℝ)
    (hrho : Measurable rho) (hnonneg : ∀ p, 0 ≤ rho p)
    (hsource : ∀ n p, p ∈ disjointifyCover U n → projection p ∈ U n)
    (hzero : ∀ n p, p ∈ disjointifyCover U n →
      (projection p).1 = a0)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n p, p ∈ disjointifyCover U n →
      dist p (projection p) ≤ kappa * rho p)
    (normal : Measure A) (tangent : Measure T)
    [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    [IsFiniteMeasure (normal.prod tangent)]
    [IsProbabilityMeasure (normal.prod tangent)]
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (disjointifyCover U) N,
        gaussianLikelihood rho epsilon p ∂(normal.prod tangent)) /
          epsilon ^ q < eta := by
  exact exists_eventual_selected_gaussian_tail_of_commonFrame_retraction
    U hopen hcell (commonFrameOwnerZeroTrace U a0) a0
    (fun n p hp => commonFrameOwnerZeroTrace_first_eq U a0 n hp)
    hcover projection rho hrho hnonneg
    (fun n p hp => source_preserving_projection_mem_ownerZeroTrace
      U a0 projection hsource hzero n hp)
    hkappa hdist normal tangent q D hD hnormal htight heta

end
end VPSP.N2GenericRetractionCommonFrameTail20260927

#print axioms VPSP.N2GenericRetractionCommonFrameTail20260927.source_preserving_projection_mem_ownerZeroTrace
#print axioms VPSP.N2GenericRetractionCommonFrameTail20260927.selected_sublevel_subset_commonFrameIncidenceTube
#print axioms VPSP.N2GenericRetractionCommonFrameTail20260927.exists_selected_sublevel_small_power_charge
#print axioms VPSP.N2GenericRetractionCommonFrameTail20260927.exists_eventual_selected_gaussian_tail_of_commonFrame_retraction
#print axioms VPSP.N2GenericRetractionCommonFrameTail20260927.exists_eventual_selected_gaussian_tail_of_source_retraction
