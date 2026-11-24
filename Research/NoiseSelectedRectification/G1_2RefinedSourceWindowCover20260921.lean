import Research.NoiseSelectedRectification.P2NSRSGlobalPhysicalCover
import Mathlib.Topology.Compactness.Lindelof

/-!
# Refined source/window cover of the literal zero fibre

This module isolates the topological part of the G1-2 replacement route.
It does **not** manufacture an ambient common-window neighbourhood from the
fixed-source Euclidean coordinate window.  Given such a neighbourhood at
each literal fibre point, it intersects it with the reciprocal-grid COV
source, obtains a strictly positive ambient subsource radius, and extracts a
countable cover by Lindelöf.

No slice-image, Borel tangent pullback, area, allocation, or posterior claim
is made here.
-/

namespace VPSP.G1_2RefinedSourceWindowCover20260921

open Filter Metric Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGlobalPhysicalCover

noncomputable section

/-- The physical source obtained by imposing a separately supplied ambient
common-window neighbourhood on the reciprocal-grid COV source selected at a
literal zero-fibre point. -/
def refinedSourceWindowNeighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (x : data.zeroFibre) : Set (NSRSAmbient d) :=
  zeroFibreCanonicalSource data hclean howner x ∩ commonWindow x

/-- If a supplied common window is open and contains its centre, then its
intersection with the canonical reciprocal-grid source is open and still
contains that centre. -/
theorem refinedSourceWindowNeighborhood_isOpen_mem
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x)
    (x : data.zeroFibre) :
    IsOpen (refinedSourceWindowNeighborhood data hclean howner commonWindow x) ∧
      (x : NSRSAmbient d) ∈
        refinedSourceWindowNeighborhood data hclean howner commonWindow x := by
  constructor
  · exact (zeroFibreCanonicalSource_isOpen data hclean howner x).inter (hopen x)
  · exact ⟨mem_zeroFibreCanonicalSource data hclean howner x, hmem x⟩

/-- At every centre which has an ambient open common-window neighbourhood,
there is a positive Euclidean radius lying simultaneously in the reciprocal
COV source and that common window. -/
theorem exists_pos_refinedSourceWindow_ball_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x)
    (x : data.zeroFibre) :
    ∃ r : ℝ, 0 < r ∧
      ball (x : NSRSAmbient d) r ⊆
        refinedSourceWindowNeighborhood data hclean howner commonWindow x := by
  obtain ⟨hopen', hx⟩ :=
    refinedSourceWindowNeighborhood_isOpen_mem data hclean howner commonWindow hopen hmem x
  rcases Metric.mem_nhds_iff.mp (hopen'.mem_nhds hx) with ⟨r, hr, hball⟩
  exact ⟨r, hr, hball⟩

/-- Lindelöf turns the point-centred refined source/window neighbourhoods into
one countable cover of the literal zero fibre.  The common-window hypotheses
are explicit: the preceding fixed-source coordinate theorem supplies only a
coordinate-space compact window, so deriving this ambient-neighbourhood input
remains the separate local geometric obligation. -/
theorem exists_countable_refinedSourceWindow_cover_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (hopen : ∀ x, IsOpen (commonWindow x))
    (hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x) :
    ∃ C : Set data.zeroFibre, C.Countable ∧
      data.zeroFibre ⊆ ⋃ x ∈ C,
        refinedSourceWindowNeighborhood data hclean howner commonWindow x := by
  apply (HereditarilyLindelofSpace.isLindelof data.zeroFibre).elim_countable_subcover
  · intro x
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem x).1
  · intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    exact (refinedSourceWindowNeighborhood_isOpen_mem data hclean howner
      commonWindow hopen hmem ⟨z, hz⟩).2

end
end VPSP.G1_2RefinedSourceWindowCover20260921

#print axioms VPSP.G1_2RefinedSourceWindowCover20260921.exists_pos_refinedSourceWindow_ball_subset
#print axioms VPSP.G1_2RefinedSourceWindowCover20260921.exists_countable_refinedSourceWindow_cover_zeroFibre
