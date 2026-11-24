import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Front-loaded local-ball allocation

A least-index allocation need not retain interior at every cell.  For a
*selected* local argument, however, a chosen open ball can be placed at index
zero and the remaining countable cover can be allocated afterwards.  The
zeroth allocated cell is then literally that ball (intersected with the domain
being allocated), while the whole domain retains the original cover.

This is a scoped replacement allocation, not the existing canonical NSR-S
allocation.  Its local charge is therefore a charge for this new partition;
an additional reassembly theorem is required before it can be substituted in
canonical tail budgets.
-/

namespace VPSP.G2_2FrontloadedLocalBallAllocation20260923

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation

noncomputable section

/-- Put a selected local cell before a countable family. -/
def frontload {X : Type*} (V : Set X) (U : ℕ → Set X) : ℕ → Set X
  | 0 => V
  | n + 1 => U n

@[simp] theorem frontload_zero {X : Type*} (V : Set X) (U : ℕ → Set X) :
    frontload V U 0 = V := rfl

@[simp] theorem frontload_succ {X : Type*} (V : Set X) (U : ℕ → Set X) (n : ℕ) :
    frontload V U (n + 1) = U n := rfl

/-- The first least-index child of a front-loaded family loses nothing. -/
theorem disjointifyCover_frontload_zero {X : Type*} (V : Set X) (U : ℕ → Set X) :
    disjointifyCover (frontload V U) 0 = V := by
  simp [disjointifyCover, frontload]

/-- Adding a local cell already lying in the allocated domain does not change
what the source family covers on that domain. -/
theorem subset_iUnion_frontload_of_subset_iUnion
    {X : Type*} (D V : Set X) (U : ℕ → Set X)
    (_hV : V ⊆ D) (hcover : D ⊆ ⋃ n, U n) :
    D ⊆ ⋃ n, frontload V U n := by
  intro x hx
  rcases Set.mem_iUnion.mp (hcover hx) with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n + 1, by simpa [frontload] using hn⟩

/-- A selected open local cell can be retained as the zeroth Borel allocation
child while the original countable cover still covers the same domain. -/
theorem frontloaded_open_allocation_at_anchor
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (D V : Set X) (U : ℕ → Set X) (x : X)
    (hDopen : IsOpen D) (hVopen : IsOpen V) (hxD : x ∈ D) (hxV : x ∈ V)
    (hUopen : ∀ n, IsOpen (U n)) (hcover : D ⊆ ⋃ n, U n) :
    let W := frontload (V ∩ D) U
    (∀ n, IsOpen (W n)) ∧
      (∀ n, MeasurableSet (disjointifyCover W n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover W)) ∧
      D ⊆ ⋃ n, disjointifyCover W n ∧
      disjointifyCover W 0 = V ∩ D ∧
      disjointifyCover W 0 ∈ 𝓝 x := by
  dsimp
  refine ⟨?_, ?_, pairwiseDisjoint_disjointifyCover _, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hVopen.inter hDopen
    | succ n => simpa [frontload] using hUopen n
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    cases k with
    | zero => exact (hVopen.inter hDopen).measurableSet
    | succ k => exact (hUopen k).measurableSet
  · intro y hy
    have hyraw : y ∈ ⋃ n, frontload (V ∩ D) U n :=
      subset_iUnion_frontload_of_subset_iUnion D (V ∩ D) U (inter_subset_right) hcover hy
    rw [iUnion_disjointifyCover_eq]
    exact hyraw
  · exact disjointifyCover_frontload_zero _ _
  · rw [disjointifyCover_frontload_zero]
    exact (hVopen.inter hDopen).mem_nhds ⟨hxV, hxD⟩

/-- Any positive measure carried by a local sub-slice is retained by the
front-loaded zeroth cell.  This is the charge certificate for the new local
partition; it makes no claim about the old canonical charge series. -/
theorem positive_measure_frontloaded_zero_of_positive_subslice
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D V B : Set X) (U : ℕ → Set X)
    (hB : B ⊆ V ∩ D) (hpos : 0 < μ B) :
    0 < μ (disjointifyCover (frontload (V ∩ D) U) 0) := by
  rw [disjointifyCover_frontload_zero]
  exact lt_of_lt_of_le hpos (measure_mono hB)

/-- The retained local charge also admits the explicit monotone lower bound
needed to insert a previously established actual-slice certificate. -/
theorem measure_le_frontloaded_zero_of_subslice
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D V B : Set X) (U : ℕ → Set X) (hB : B ⊆ V ∩ D) :
    μ B ≤ μ (disjointifyCover (frontload (V ∩ D) U) 0) := by
  rw [disjointifyCover_frontload_zero]
  exact measure_mono hB


/-- A literal zero-fibre anchor admits a **new**, front-loaded near-level
allocation whose zeroth cell is an ambient neighbourhood of that anchor.
The remainder is an ordinary countable canonical-source cover.  Unlike the
fixed canonical allocation, this construction deliberately depends on `x`.
It has the same near-level coverage and remains inside the canonical physical
region, but has no automatic identification with the fixed canonical charge
series. -/
theorem exists_nsrs_frontloaded_local_source_allocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (x : data.zeroFibre) :
    ∃ W : ℕ → Set (NSRSAmbient d),
      (∀ n, MeasurableSet (disjointifyCover W n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover W)) ∧
      residualNearLevelSet data (Classical.choose hnonescape) ⊆
        ⋃ n, disjointifyCover W n ∧
      (∀ n, disjointifyCover W n ⊆ canonicalPhysicalRegion data hclean howner) ∧
      disjointifyCover W 0 ∈ 𝓝 (x : NSRSAmbient d) := by
  let D := residualNearLevelSet data (Classical.choose hnonescape)
  let xn : D := ⟨x, by
    change ‖data.residual (x : NSRSAmbient d)‖ < Classical.choose hnonescape
    rw [x.property]
    simpa using (Classical.choose_spec hnonescape).1⟩
  let V := nearLevelCanonicalSource data hclean howner hnonescape xn
  have hDopen : IsOpen D := by
    change IsOpen {z | ‖data.residual z‖ < Classical.choose hnonescape}
    exact isOpen_lt ((hclean.1.continuous.sub continuous_const).norm) continuous_const
  have hxD : (x : NSRSAmbient d) ∈ D := xn.property
  have hVopen : IsOpen V :=
    isOpen_nearLevelCanonicalSource data hclean howner hnonescape xn
  have hxV : (x : NSRSAmbient d) ∈ V := by
    simpa [xn] using mem_nearLevelCanonicalSource data hclean howner hnonescape xn
  rcases exists_enumerated_disjoint_nearLevelCanonicalAllocation
    data hclean howner hnonescape hne with ⟨centers, hopen, hmeas, hdisj, hcov, hregion⟩
  let U : ℕ → Set (NSRSAmbient d) :=
    fun n => nearLevelCanonicalSource data hclean howner hnonescape (centers n)
  have hlocal := frontloaded_open_allocation_at_anchor D V U (x : NSRSAmbient d)
    hDopen hVopen hxD hxV (by intro n; exact hopen n) (by
      intro z hz
      rw [← iUnion_disjointifyCover_eq]
      exact hcov hz)
  refine ⟨frontload (V ∩ D) U, hlocal.2.1, hlocal.2.2.1, hlocal.2.2.2.1, ?_, hlocal.2.2.2.2.2⟩
  intro n z hz
  rcases n with _ | n
  · rw [disjointifyCover_frontload_zero] at hz
    exact canonicalSourceOfIndex_subset_canonicalPhysicalRegion data hclean howner _ hz.1
  · have hzU : z ∈ U n := hz.1
    exact canonicalSourceOfIndex_subset_canonicalPhysicalRegion data hclean howner _ hzU

end
end VPSP.G2_2FrontloadedLocalBallAllocation20260923

#print axioms VPSP.G2_2FrontloadedLocalBallAllocation20260923.frontloaded_open_allocation_at_anchor
#print axioms VPSP.G2_2FrontloadedLocalBallAllocation20260923.positive_measure_frontloaded_zero_of_positive_subslice
#print axioms VPSP.G2_2FrontloadedLocalBallAllocation20260923.exists_nsrs_frontloaded_local_source_allocation
