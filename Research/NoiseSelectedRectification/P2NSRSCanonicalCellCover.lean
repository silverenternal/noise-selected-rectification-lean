import Research.NoiseSelectedRectification.P2NSRSOwnedLocalCOVCell
import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable canonical quantitative COV covers for literal NSR-S strata

This node joins two previously separate N1 facts.  A local owned COV cell is
not merely available at each point: its radius and ambientization are selected
from the derivative-derived canonical chart, then a countable family of those
*same* balls is obtained by Lindelöf and disjointified.  Thus the Borel cells
used below inherit a real COV source, a locally Borel inverse, and literal
`F = target` ownership.  This is still not a Hausdorff/coarea theorem: the
remaining N1 work is the intrinsic determinant comparison.
-/

namespace VPSP.P2NSRSCanonicalCellCover

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

/-- The full derived contract carried by a canonical local cell.  Keeping the
contract as a proposition is important: radii and lower bounds are selected
from the residual theorem below, not added to `NSRSFibreSkeleton`. -/
def IsCanonicalOwnedCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ) : Prop :=
  0 < r ∧ 0 < c ∧
    localCOVCellSource (x : NSRSAmbient d) r ⊆
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source ∧
    MeasurableSet (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Set.InjOn (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
      (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Measurable (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      HasFDerivWithinAt
        (localCOVCellChart data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z)
        (localCOVCellSource (x : NSRSAmbient d) r) z) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      c ≤ |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det|) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det -
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
          (x : NSRSAmbient d)).det| < 1) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
            (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ)) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      data.forward z = data.target ↔ z ∈ data.stratum alpha)

/-- The canonical local theorem supplies the preceding certificate at every
literal stratum point.  The fixed tolerance `1` only makes the selection
total; later distortion estimates must use their own quantitative tolerance. -/
theorem exists_canonicalOwnedCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    ∃ r c : ℝ, IsCanonicalOwnedCOVCell data hclean alpha x r c := by
  simpa only [IsCanonicalOwnedCOVCell] using
    (exists_canonical_quantitative_owned_localCOVCell data hclean howner alpha x.property
      (show (0 : ℝ) < 1 by norm_num))

noncomputable def canonicalOwnedCellRadius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) : ℝ :=
  Classical.choose (exists_canonicalOwnedCOVCell data hclean howner alpha x)

noncomputable def canonicalOwnedCellJacobianLower
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) : ℝ :=
  Classical.choose
    (Classical.choose_spec (exists_canonicalOwnedCOVCell data hclean howner alpha x))

theorem canonicalOwnedCell_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    IsCanonicalOwnedCOVCell data hclean alpha x
      (canonicalOwnedCellRadius data hclean howner alpha x)
      (canonicalOwnedCellJacobianLower data hclean howner alpha x) :=
  Classical.choose_spec
    (Classical.choose_spec (exists_canonicalOwnedCOVCell data hclean howner alpha x))

/-- The literal source ball attached to one stratum point after canonical
selection. -/
def canonicalOwnedCellSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) : Set (NSRSAmbient d) :=
  localCOVCellSource (x : NSRSAmbient d)
    (canonicalOwnedCellRadius data hclean howner alpha x)

theorem canonicalOwnedCellSource_isOpen
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    IsOpen (canonicalOwnedCellSource data hclean howner alpha x) := by
  exact Metric.isOpen_ball

theorem mem_canonicalOwnedCellSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    (x : NSRSAmbient d) ∈ canonicalOwnedCellSource data hclean howner alpha x := by
  exact Metric.mem_ball_self (canonicalOwnedCell_spec data hclean howner alpha x).1

theorem canonicalOwnedCellSource_recognizes_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha)
    {z : NSRSAmbient d} (hz : z ∈ canonicalOwnedCellSource data hclean howner alpha x) :
    data.forward z = data.target ↔ z ∈ data.stratum alpha :=
  (canonicalOwnedCell_spec data hclean howner alpha x).2.2.2.2.2.2.2.2.2.2 z hz

/-- On every closed subcell contained in the selected physical source, the
literal stratum is a closed set.  This is not a measurability assumption on a
declared stratum: it follows by replacing the literal label with the actual
equation `forward = target` on the owner cell, then using continuity of the
derived residual.  It is the local Borel-side certificate needed before a
Hausdorff/coarea section can be assembled. -/
theorem isClosed_inter_canonicalOwnedCellClosedBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) (rho : ℝ)
    (hsub : Metric.closedBall (x : NSRSAmbient d) rho ⊆
      canonicalOwnedCellSource data hclean howner alpha x) :
    IsClosed (data.stratum alpha ∩ Metric.closedBall (x : NSRSAmbient d) rho) := by
  have hforward : Continuous data.forward :=
    hclean.1.continuous
  have hzero_closed : IsClosed (data.forward ⁻¹' ({data.target} : Set (NSRSAmbient m))) :=
    isClosed_singleton.preimage hforward
  have heq : data.stratum alpha ∩ Metric.closedBall (x : NSRSAmbient d) rho =
      data.forward ⁻¹' ({data.target} : Set (NSRSAmbient m)) ∩
        Metric.closedBall (x : NSRSAmbient d) rho := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_stratum, hz_ball⟩
      exact ⟨forward_eq_target_of_mem_stratum data alpha hz_stratum, hz_ball⟩
    · rintro ⟨hz_target, hz_ball⟩
      exact ⟨(canonicalOwnedCellSource_recognizes_stratum data hclean howner alpha x
        (hsub hz_ball)).mp hz_target, hz_ball⟩
  rw [heq]
  exact hzero_closed.inter Metric.isClosed_closedBall

/-- In the actual canonical ambientized coordinate, the first product
coordinate is exactly the frozen derivative-range residual.  This names the
normal coordinate used by the later slice calculation; no auxiliary frame is
introduced. -/
theorem canonicalOwnedCellChart_targetCoordinate_fst
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (z : NSRSAmbient d) :
    ((canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
      (localCOVCellChart data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z)).1 =
      derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
        (data.forward z) := by
  exact ambientizedRankSelectedProductChart_fst data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))

/-- On the selected canonical physical source, the literal target fibre is
exactly the zero normal-coordinate slice of the actual COV chart.  This is
the image-side form of stratum ownership that a future Hausdorff/coarea
argument needs; it is not yet a disintegration identity. -/
theorem canonicalOwnedCell_forward_eq_target_iff_targetCoordinate_fst
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) {z : NSRSAmbient d}
    (hz : z ∈ canonicalOwnedCellSource data hclean howner alpha x) :
    data.forward z = data.target ↔
    ((canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
      (localCOVCellChart data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z)).1 =
        derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
          (data.forward (x : NSRSAmbient d)) := by
  have htarget := canonicalOwnedCellSource_recognizes_stratum
    data hclean howner alpha x hz
  rcases canonicalOwnedCell_spec data hclean howner alpha x with
    ⟨_, _, _, _, _, _, _, _, _, hslice, _⟩
  rw [canonicalOwnedCellChart_targetCoordinate_fst data hclean alpha x z]
  have hslice' : z ∈ data.stratum alpha ↔
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z).1 =
        derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
          (data.forward (x : NSRSAmbient d)) := by
    simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] using
      hslice z hz
  rw [rankSelectedOrthogonalProductChart_fst] at hslice'
  exact htarget.trans hslice'

/-- The restriction of the canonical chart to its selected physical source is
a measurable embedding.  Thus every canonical local image is Borel and has
a measurable inverse on that image; the statement is attached to the same
selected radius that owns the literal stratum, rather than to an auxiliary
chart cover. -/
theorem canonicalOwnedCellChart_restrict_measurableEmbedding
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    MeasurableEmbedding
      ((canonicalOwnedCellSource data hclean howner alpha x).restrict
        (localCOVCellChart data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)))) := by
  have hsource := (canonicalOwnedCell_spec data hclean howner alpha x).2.2.1
  exact localCOVCellChart_restrict_measurableEmbedding_of_source_subset
    data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
    (canonicalOwnedCellRadius data hclean howner alpha x) hsource

/-- The image of one selected canonical source cell is measurable.  This is
the Borel image to which a future nonlinear coarea theorem must be applied;
the present result deliberately makes no Hausdorff-density claim. -/
theorem measurableSet_canonicalOwnedCellImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    MeasurableSet
      (localCOVCellImage data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
        (canonicalOwnedCellRadius data hclean howner alpha x)) := by
  have hsource := (canonicalOwnedCell_spec data hclean howner alpha x).2.2.1
  exact localCOVCellImage_measurable_of_source_subset
    data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
    (canonicalOwnedCellRadius data hclean howner alpha x) hsource

/-- The selected canonical image has the exact nonlinear square
change-of-variables formula with its actual derivative.  This is the last
ambient-volume identity available before passing to the zero normal slice:
it deliberately keeps the square Jacobian visible, so it cannot be mistaken
for the still-missing stratum Hausdorff/coarea formula. -/
theorem integralOn_canonicalOwnedCellImage_eq_integralOn_actualDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellImage data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
        (canonicalOwnedCellRadius data hclean howner alpha x), g w =
      ∫ z in canonicalOwnedCellSource data hclean howner alpha x,
        |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| *
          g (localCOVCellChart data hclean (x : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z) := by
  have hsource := (canonicalOwnedCell_spec data hclean howner alpha x).2.2.1
  exact integralOn_localCOVCellImage_eq_integralOn_actualDerivative
    data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
    (canonicalOwnedCellRadius data hclean howner alpha x) hsource g

/-- Lindelöf gives a countable cover by the actual canonical COV source
balls, not only by ownership neighbourhoods. -/
theorem exists_countable_canonicalOwnedCell_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) :
    ∃ C : Set (data.stratum alpha), C.Countable ∧
      data.stratum alpha ⊆ ⋃ x ∈ C, canonicalOwnedCellSource data hclean howner alpha x := by
  apply (HereditarilyLindelofSpace.isLindelof (data.stratum alpha)).elim_countable_subcover
  · intro x
    exact canonicalOwnedCellSource_isOpen data hclean howner alpha x
  · intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    exact mem_canonicalOwnedCellSource data hclean howner alpha ⟨z, hz⟩

/-- The canonical COV sources admit a countable, pairwise-disjoint Borel
physical allocation.  Every allocated cell is a subset of one named canonical
COV source and hence retains literal target/stratum recognition. -/
theorem exists_enumerated_disjoint_canonicalOwnedCOVCells
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hne : (data.stratum alpha).Nonempty) :
    ∃ centers : ℕ → data.stratum alpha,
      let U : ℕ → Set (NSRSAmbient d) :=
        fun n => canonicalOwnedCellSource data hclean howner alpha (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.stratum alpha ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n {z}, z ∈ disjointifyCover U n →
        (data.forward z = data.target ↔ z ∈ data.stratum alpha)) ∧
      (∀ n, IsCanonicalOwnedCOVCell data hclean alpha (centers n)
        (canonicalOwnedCellRadius data hclean howner alpha (centers n))
        (canonicalOwnedCellJacobianLower data hclean howner alpha (centers n))) := by
  rcases exists_countable_canonicalOwnedCell_cover data hclean howner alpha with ⟨C, hC, hcover⟩
  have hCne : C.Nonempty := by
    rcases hne with ⟨z, hz⟩
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, _⟩
    exact ⟨x, hxC⟩
  rcases hC.exists_surjective hCne with ⟨f, hsurj⟩
  let centers : ℕ → data.stratum alpha := fun n => (f n : data.stratum alpha)
  let U : ℕ → Set (NSRSAmbient d) :=
    fun n => canonicalOwnedCellSource data hclean howner alpha (centers n)
  refine ⟨centers, ?_, ?_, pairwiseDisjoint_disjointifyCover U, ?_, ?_, ?_⟩
  · intro n
    exact canonicalOwnedCellSource_isOpen data hclean howner alpha (centers n)
  · intro n
    apply measurableSet_disjointifyCover
    intro k
    exact (canonicalOwnedCellSource_isOpen data hclean howner alpha (centers k)).measurableSet
  · intro z hz
    rcases Set.mem_iUnion.1 (hcover hz) with ⟨x, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hxC, hzx⟩
    obtain ⟨n, hn⟩ := hsurj ⟨x, hxC⟩
    have hcenter : centers n = x := by
      simpa only [centers] using congrArg Subtype.val hn
    have hU : z ∈ U n := by simpa [U, hcenter] using hzx
    rw [iUnion_disjointifyCover_eq]
    exact Set.mem_iUnion.2 ⟨n, hU⟩
  · intro n z hz
    exact canonicalOwnedCellSource_recognizes_stratum data hclean howner alpha (centers n) hz.1
  · intro n
    exact canonicalOwnedCell_spec data hclean howner alpha (centers n)

end

end VPSP.P2NSRSCanonicalCellCover

#print axioms VPSP.P2NSRSCanonicalCellCover.canonicalOwnedCell_spec
#print axioms VPSP.P2NSRSCanonicalCellCover.isClosed_inter_canonicalOwnedCellClosedBall
#print axioms VPSP.P2NSRSCanonicalCellCover.canonicalOwnedCellChart_targetCoordinate_fst
#print axioms VPSP.P2NSRSCanonicalCellCover.canonicalOwnedCell_forward_eq_target_iff_targetCoordinate_fst
#print axioms VPSP.P2NSRSCanonicalCellCover.canonicalOwnedCellChart_restrict_measurableEmbedding
#print axioms VPSP.P2NSRSCanonicalCellCover.measurableSet_canonicalOwnedCellImage
#print axioms VPSP.P2NSRSCanonicalCellCover.integralOn_canonicalOwnedCellImage_eq_integralOn_actualDerivative
#print axioms VPSP.P2NSRSCanonicalCellCover.exists_enumerated_disjoint_canonicalOwnedCOVCells
