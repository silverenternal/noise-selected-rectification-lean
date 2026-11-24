import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-! The actual disjoint physical allocation has vanishing unweighted prior
mass in its initial-index tail. This is a fixed-scale fact; it does not
control the mass after division by a small residual power. -/

namespace VPSP.N2ActualSelectedTailPriorMass20260926

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- The initial-index tail of a measurable allocation. -/
def allocatedTail {Ω : Type*} (cell : ℕ → Set Ω) (N : ℕ) : Set Ω :=
  ⋃ n ≥ N, cell n

theorem measurableSet_allocatedTail
    {Ω : Type*} [MeasurableSpace Ω]
    (cell : ℕ → Set Ω) (hcell : ∀ n, MeasurableSet (cell n)) (N : ℕ) :
    MeasurableSet (allocatedTail cell N) := by
  unfold allocatedTail
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => hcell n))

theorem allocatedTail_antitone
    {Ω : Type*} (cell : ℕ → Set Ω) : Antitone (allocatedTail cell) := by
  intro N M hNM x hx
  obtain ⟨n, hn, hcell⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨n, hNM.trans hn, hcell⟩

/-- Disjointness makes the intersection of every initial-index tail empty.
Without it, one point could persist in infinitely many cells. -/
theorem iInter_allocatedTail_eq_empty
    {Ω : Type*} (cell : ℕ → Set Ω)
    (hdisj : Pairwise (Function.onFun Disjoint cell)) :
    (⋂ N, allocatedTail cell N) = ∅ := by
  ext x
  simp only [mem_iInter, mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨n, -, hxn⟩ := mem_iUnion₂.mp (hx 0)
  obtain ⟨m, hnm, hxm⟩ := mem_iUnion₂.mp (hx (n + 1))
  have hne : n ≠ m := by omega
  exact (Set.disjoint_left.mp (hdisj hne)) hxn hxm

/-- Every finite prior gives vanishing unweighted mass to the actual
initial-index tails. The proof uses continuity from above on the same
measurable physical regions, rather than a replacement chart cover. -/
theorem measure_allocatedTail_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (cell : ℕ → Set Ω) (hcell : ∀ n, MeasurableSet (cell n))
    (hdisj : Pairwise (Function.onFun Disjoint cell)) :
    Tendsto (fun N => mu (allocatedTail cell N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have h := tendsto_measure_iInter_atTop
    (μ := mu) (s := allocatedTail cell)
    (fun N => (measurableSet_allocatedTail cell hcell N).nullMeasurableSet)
    (allocatedTail_antitone cell)
    ⟨0, measure_ne_top mu _⟩
  simpa only [Function.comp_def, iInter_allocatedTail_eq_empty cell hdisj,
    measure_empty] using h

/-- At each fixed residual threshold the tail sublevel mass tends to zero.
The threshold is fixed before the head is chosen; this theorem does not
provide a bound uniform after division by `t^q` as `t` tends to zero. -/
theorem measure_allocatedTail_inter_fixedSet_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (cell : ℕ → Set Ω) (hcell : ∀ n, MeasurableSet (cell n))
    (hdisj : Pairwise (Function.onFun Disjoint cell))
    (A : Set Ω) :
    Tendsto (fun N => mu (allocatedTail cell N ∩ A))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (measure_allocatedTail_tendsto_zero mu cell hcell hdisj)
  · intro N
    exact bot_le
  · intro N
    exact measure_mono inter_subset_left

/-- The same tail is now instantiated on the literal selected NSR-S
physical cells. This uses the F-derived allocation only through its proved
measurability and pairwise disjointness. -/
theorem measure_actualSelectedTail_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu] :
    Tendsto (fun N => mu (allocatedTail
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact measure_allocatedTail_tendsto_zero mu _
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)

theorem measure_actualSelectedTail_inter_fixedSet_tendsto_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (A : Set (NSRSAmbient d)) :
    Tendsto (fun N => mu (allocatedTail
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N ∩ A))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact measure_allocatedTail_inter_fixedSet_tendsto_zero mu _
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) A

end
end VPSP.N2ActualSelectedTailPriorMass20260926

#print axioms VPSP.N2ActualSelectedTailPriorMass20260926.iInter_allocatedTail_eq_empty
#print axioms VPSP.N2ActualSelectedTailPriorMass20260926.measure_allocatedTail_tendsto_zero
#print axioms VPSP.N2ActualSelectedTailPriorMass20260926.measure_allocatedTail_inter_fixedSet_tendsto_zero
#print axioms VPSP.N2ActualSelectedTailPriorMass20260926.measure_actualSelectedTail_tendsto_zero
#print axioms VPSP.N2ActualSelectedTailPriorMass20260926.measure_actualSelectedTail_inter_fixedSet_tendsto_zero
