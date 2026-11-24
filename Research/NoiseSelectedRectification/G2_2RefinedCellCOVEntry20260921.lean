import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921
import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV

/-!
# Refined zero-fibre allocation: local square-COV entry

A refined ambient allocation cell is contained in the reciprocal-grid COV
source of its selected zero-fibre centre.  Hence its *COV-chart image* is
Borel and satisfies the existing square change-of-variables identity.  This
is a genuine new entry point for refined cells.  It deliberately does not
identify the original refined cell with its chart image; that equality is not
provided by the local COV API and is required before this can bound an
ambient likelihood on the original cell.
-/

namespace VPSP.G2_2RefinedCellCOVEntry20260921

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalGridCOV VPSP.P2NSRSCanonicalBorelSubcellCOV
open VPSP.P2NSRSGlobalPhysicalCover
open VPSP.G1_2RefinedSourceWindowCover20260921

noncomputable section

/-- Every Borel subcell of a refined source/window neighbourhood has the
selected centre's literal reciprocal-grid COV certificate.  Consequently its
nonlinear COV-chart image is Borel and obeys the exact square-COV identity.
The source containment is derived from the refinement definition itself. -/
theorem refinedSourceWindow_subcell_has_squareCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (x : data.zeroFibre) (cell : Set (NSRSAmbient d))
    (hcell : MeasurableSet cell)
    (hsub : cell ⊆ refinedSourceWindowNeighborhood data hclean howner commonWindow x) :
    let alpha := chosenStratumOfZeroFibre data x
    let xalpha : data.stratum alpha := ⟨x, mem_chosenStratumOfZeroFibre data x⟩
    let k := reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha xalpha
    let r : ℝ := 1 / ((k : ℝ) + 1)
    let chart := localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
    IsCanonicalOwnedCOVCell data hclean alpha xalpha r r ∧
      cell ⊆ localCOVCellSource (x : NSRSAmbient d) r ∧
      MeasurableSet (chart '' cell) ∧
      ∀ g : NSRSAmbient d → ℝ,
        (∫ w in chart '' cell, g w) =
          ∫ z in cell,
            |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z).det| *
              g (chart z) := by
  dsimp only
  let alpha := chosenStratumOfZeroFibre data x
  let xalpha : data.stratum alpha := ⟨x, mem_chosenStratumOfZeroFibre data x⟩
  let k := reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha xalpha
  let r : ℝ := 1 / ((k : ℝ) + 1)
  let chart := localCOVCellChart data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (x : NSRSAmbient d))
  have hcert : IsCanonicalOwnedCOVCell data hclean alpha xalpha r r := by
    simpa only [alpha, xalpha, k, r] using
      reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner alpha xalpha
  have hsource : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r := by
    intro z hz
    have hz0 := (hsub hz).1
    change z ∈ reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha xalpha at hz0
    exact hz0
  refine ⟨hcert, hsource, ?_, ?_⟩
  · simpa only [chart] using
      measurableSet_canonicalOwnedCOVCellChart_image_of_subset
        data hclean howner alpha xalpha r r hcert hcell hsource
  · intro g
    simpa only [chart] using
      integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
        data hclean howner alpha xalpha r r hcert hcell hsource g

end
end VPSP.G2_2RefinedCellCOVEntry20260921

#print axioms VPSP.G2_2RefinedCellCOVEntry20260921.refinedSourceWindow_subcell_has_squareCOV
