import Research.NoiseSelectedRectification.N2CanonicalSelectedBoundaryOwner20260927
import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! In a flat physical ball-source allocation, normal projection preserves
every zero-centered source ball and the least-index selector assigns its
zero endpoint to the same or an earlier allocated cell. -/

namespace VPSP.N2FlatBallIncidenceLocalization20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926

noncomputable section

def flatBallSource (center radius : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Metric.ball ((0 : ℝ), center n) (radius n)

def flatBallCell (center radius : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  disjointifyCover (flatBallSource center radius) n

def flatZeroFibre : Set (ℝ × ℝ) := {p | p.1 = 0}

def flatPriorOwnerZeroTrace (center radius : ℕ → ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  (flatBallCell center radius n ∩ flatZeroFibre) ∪
  ⋃ k ∈ (Finset.range n : Set ℕ),
    (flatBallCell center radius k ∩ flatZeroFibre)

/-- Dropping the normal coordinate does not leave an open source ball
whose center lies on the flat zero fibre. -/
theorem flatProjection_mem_ballSource
    (center radius : ℕ → ℝ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ flatBallSource center radius n) :
    ((0 : ℝ), p.2) ∈ flatBallSource center radius n := by
  change dist ((0 : ℝ), p.2) (0, center n) < radius n
  have hdist : dist ((0 : ℝ), p.2) (0, center n) ≤
      dist p (0, center n) := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp
  exact lt_of_le_of_lt hdist hp

/-- The zero endpoint is owned by the same allocated cell or by a strictly
earlier one. This is the exact least-index physical allocation. -/
theorem flatProjection_mem_priorOwnerZeroTrace
    (center radius : ℕ → ℝ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ flatBallCell center radius n) :
    ((0 : ℝ), p.2) ∈ flatPriorOwnerZeroTrace center radius n := by
  let q : ℝ × ℝ := (0, p.2)
  have hqSource : q ∈ flatBallSource center radius n :=
    flatProjection_mem_ballSource center radius n hp.1
  have hqZero : q ∈ flatZeroFibre := rfl
  by_cases hqCell : q ∈ flatBallCell center radius n
  · exact Or.inl ⟨hqCell, hqZero⟩
  · obtain ⟨k, hk, hkCell⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell
        (flatBallSource center radius) n hqSource hqCell
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr hk, ⟨hkCell, hqZero⟩⟩)

/-- The flat F(a,t)=a ball-source subclass satisfies the matching-scale
incidence localization with universal factor two. No summability premise
or chart coefficient appears. -/
theorem flatBallCell_sublevel_subset_priorOwnerThickening
    (center radius : ℕ → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    flatBallCell center radius n ∩ {p | |p.1| ≤ t} ⊆
      Metric.thickening (2 * t) (flatPriorOwnerZeroTrace center radius n) := by
  intro p hp
  apply Metric.mem_thickening_iff.mpr
  refine ⟨((0 : ℝ), p.2),
    flatProjection_mem_priorOwnerZeroTrace center radius n hp.1, ?_⟩
  have hdist : dist p ((0 : ℝ), p.2) = |p.1| := by
    rw [Prod.dist_eq]
    simp
  rw [hdist]
  exact lt_of_le_of_lt hp.2 (by linarith)

/-- The one-time physical incidence tube of an initial flat-ball selected
tail. The union is measured once, regardless of overlaps among the earlier
owner traces `T_n`. -/
def flatBallIncidenceTube (center radius : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    Set (ℝ × ℝ) :=
  ⋃ n ∈ {n : ℕ | N ≤ n},
    flatBallCell center radius n ∩
      Metric.thickening (2 * t) (flatPriorOwnerZeroTrace center radius n)

theorem flatBallTail_sublevel_subset_incidenceTube
    (center radius : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    allocatedTail (flatBallCell center radius) N ∩
      {p | |p.1| ≤ t} ⊆ flatBallIncidenceTube center radius N t := by
  intro p hp
  obtain ⟨n, hn, hcell⟩ := mem_iUnion₂.mp hp.1
  exact mem_iUnion₂.mpr ⟨n, hn,
    ⟨hcell, flatBallCell_sublevel_subset_priorOwnerThickening
      center radius n ht ⟨hcell, hp.2⟩⟩⟩

/-- In the flat zero-centered ball subclass, the matching-scale localization
premise is fully derived. Only the one-time physical incidence charge remains
as a quantitative hypothesis for a uniform rank-one tail. -/
theorem exists_eventual_flatBall_likelihood_tail_of_incidenceCharge
    (center radius : ℕ → ℝ)
    (mu : Measure (ℝ × ℝ)) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hcharge : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (flatBallIncidenceTube center radius N t) ≤ C N * t)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (flatBallCell center radius) N,
        VPSP.P2SublevelEvidencePowerLaw.gaussianLikelihood
          (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon < eta := by
  have hrho : Measurable (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  have hcell : ∀ n, MeasurableSet (flatBallCell center radius n) := by
    intro n
    exact measurableSet_disjointifyCover (flatBallSource center radius)
      (fun k => Metric.isOpen_ball.measurableSet) n
  have hvolume : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (allocatedTail (flatBallCell center radius) N ∩
        {p | |p.1| ≤ t}) ≤ C N * t ^ (1 : ℕ) := by
    intro N t ht htdelta
    have hmono := measureReal_mono
      (flatBallTail_sublevel_subset_incidenceTube center radius N ht)
      (measure_ne_top mu _)
    simpa only [pow_one] using hmono.trans (hcharge N t ht htdelta)
  have hresult := exists_eventual_uniform_restricted_gaussian_tail
    mu (fun p : ℝ × ℝ => |p.1|) hrho (fun _ => abs_nonneg _)
    (allocatedTail (flatBallCell center radius))
    (measurableSet_allocatedTail _ hcell) hdelta 1 C hC hvolume heta
  simpa only [pow_one] using hresult

end
end VPSP.N2FlatBallIncidenceLocalization20260927

#print axioms VPSP.N2FlatBallIncidenceLocalization20260927.flatProjection_mem_ballSource
#print axioms VPSP.N2FlatBallIncidenceLocalization20260927.flatProjection_mem_priorOwnerZeroTrace
#print axioms VPSP.N2FlatBallIncidenceLocalization20260927.flatBallCell_sublevel_subset_priorOwnerThickening
#print axioms VPSP.N2FlatBallIncidenceLocalization20260927.exists_eventual_flatBall_likelihood_tail_of_incidenceCharge
