import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926
import Research.NoiseSelectedRectification.N2DisjointifyFiniteSourceHead20260926
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-! A finite head of the original periodic canonical selected cells contains
one positive-thickness physical rectangle over each compact sheet core.
This is geometric coverage, before any finite-noise likelihood comparison. -/

namespace VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927

open Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2DisjointifyFiniteSourceHead20260926

noncomputable section

/-- Normal first, tangent second, as required by the compact-core tube
lemma. The output is the literal periodic physical ambient plane. -/
def periodicPhysicalNormalTangent (p : ℝ × ℝ) : NSRSAmbient 2 :=
  pairToPlane (p.2, p.1)

theorem continuous_periodicPhysicalNormalTangent :
    Continuous periodicPhysicalNormalTangent := by
  have hfun : periodicPhysicalNormalTangent =
      fun p : ℝ × ℝ => pairToPlaneLinear (p.2, p.1) := by
    funext p
    exact (pairToPlaneLinear_apply _).symm
  rw [hfun]
  exact pairToPlaneLinear.continuous.comp (continuous_snd.prodMk continuous_fst)

def periodicSelectedRawSource
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicPhysicalNormalTangent ⁻¹'
    nearLevelCanonicalAllocationSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- The original noncomputably enumerated periodic sources have a finite
head containing one uniform physical normal tube over a compact sheet core.
No new source atlas or hand-chosen cover is introduced. -/
theorem exists_finite_periodic_source_head_uniform_normal_tube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ head : Finset ℕ, ∃ δ : ℝ, 0 < δ ∧
      (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
        ⋃ n ∈ head, periodicSelectedRawSource hnonescape hne n := by
  let U := periodicSelectedRawSource hnonescape hne
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).preimage
      continuous_periodicPhysicalNormalTangent
  have hcover : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    have ha' : a = 0 := by simpa using ha
    subst a
    have hzero : periodicPhysicalNormalTangent (0, t) ∈
        periodicNSRSSkeleton.zeroFibre := by
      rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion]
      refine Set.mem_iUnion.mpr ⟨Sum.inl (), ?_⟩
      change (planeToPair (pairToPlane (t, 0))).2 = 0
      simp [planeToPair_pairToPlane]
    have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hzero
    rcases Set.mem_iUnion.mp hregion with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn.1⟩
  exact exists_finite_head_uniform_normal_tube U hopen K hK 0 hcover

/-- Least-index disjointification promotes that finite raw-source head to
the same original selected allocation. The rectangle has positive, albeit
core-dependent, physical normal thickness. -/
theorem exists_initial_periodic_selected_head_uniform_normal_tube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
        ⋃ n ∈ Finset.range N,
          periodicPhysicalNormalTangent ⁻¹'
            nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  obtain ⟨head, δ, hδ, htube⟩ :=
    exists_finite_periodic_source_head_uniform_normal_tube hnonescape hne K hK
  let V := nearLevelCanonicalAllocationSource periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  refine ⟨head.sup id + 1, δ, hδ, ?_⟩
  intro p hp
  have hraw : p ∈ ⋃ n ∈ head, periodicSelectedRawSource hnonescape hne n := htube hp
  have hrawPhysical : periodicPhysicalNormalTangent p ∈ ⋃ n ∈ head, V n := by
    simpa only [V, periodicSelectedRawSource, Set.mem_iUnion, Set.mem_preimage] using hraw
  have hselected := finite_source_head_subset_selected_prefix V head hrawPhysical
  rcases Set.mem_iUnion.mp hselected with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hnrange, hncell⟩
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnrange, ?_⟩⟩
  exact hncell

/-- Every later literal periodic selected cell avoids the two-dimensional
physical normal×tangent rectangle covered by that initial head. -/
theorem exists_initial_periodic_selected_tail_avoids_uniform_normal_tube
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (⋃ n ≥ N, periodicPhysicalNormalTangent ⁻¹'
        nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) ⊆
        ((Metric.ball (0 : ℝ) δ) ×ˢ K)ᶜ := by
  obtain ⟨N, δ, hδ, htube⟩ :=
    exists_initial_periodic_selected_head_uniform_normal_tube hnonescape hne K hK
  refine ⟨N, δ, hδ, ?_⟩
  let C : ℕ → Set (ℝ × ℝ) := fun n => periodicPhysicalNormalTangent ⁻¹'
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij)
      hpi hpj
  exact later_disjoint_cells_avoid_initial_tube C hdis N
    ((Metric.ball (0 : ℝ) δ) ×ˢ K) htube

end
end VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927

#print axioms VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927.exists_finite_periodic_source_head_uniform_normal_tube
#print axioms VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927.exists_initial_periodic_selected_head_uniform_normal_tube
#print axioms VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927.exists_initial_periodic_selected_tail_avoids_uniform_normal_tube
