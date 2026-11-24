import Research.NoiseSelectedRectification.P2NSRSGlobalPhysicalCover
import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV
import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-!
# Global canonical allocation: cellwise physical COV consumer

The Lindelöf allocation in `P2NSRSGlobalPhysicalCover` is a single countable
disjointification of reciprocal-grid canonical sources.  This module records
the exact physical change-of-variables theorem that survives that
disjointification: every allocated cell is a measurable subcell of its own
canonical COV source, so its chart image is measurable and its integral is
given by the literal derivative determinant.

This is a genuine N2 global assembly middleware.  It does not identify the
physical image with a Hausdorff zero-slice image, add normal transport, or
assert a common Gaussian budget.
-/

namespace VPSP.N2GlobalCanonicalSubcellCOVAssembly20260925

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSCanonicalBorelSubcellCOV

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

private theorem globalCell_subset_source
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    globalCanonicalAllocatedCell data hclean howner hne n ⊆
      reciprocalGridCanonicalOwnedCOVCellSource data hclean howner
        (chosenStratumOfZeroFibre data
          (globalCanonicalAllocationCenters data hclean howner hne n))
        ⟨(globalCanonicalAllocationCenters data hclean howner hne n :
            NSRSAmbient d),
          mem_chosenStratumOfZeroFibre data
            (globalCanonicalAllocationCenters data hclean howner hne n)⟩ := by
  intro z hz
  exact hz.1

/-- The chart image of each global allocated cell is measurable.  The
disjointification is used only as a measurable subcell of the same literal
canonical source; no image-shape assumption is added. -/
theorem measurableSet_globalCanonicalAllocatedCell_chart_image
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet
      (localCOVCellChart data hclean
        (globalCanonicalAllocationCenters data hclean howner hne n :
          NSRSAmbient d)
        (canonicalTargetToAmbient data hclean
          (globalCanonicalAllocationCenters data hclean howner hne n)) ''
        globalCanonicalAllocatedCell data hclean howner hne n) := by
  let z := globalCanonicalAllocationCenters data hclean howner hne n
  let x : data.stratum (chosenStratumOfZeroFibre data z) :=
    ⟨(z : NSRSAmbient d), mem_chosenStratumOfZeroFibre data z⟩
  let α := chosenStratumOfZeroFibre data z
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  exact measurableSet_canonicalOwnedCOVCellChart_image_of_subset
    data hclean howner α x
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
    hcert
    (measurableSet_globalCanonicalAllocatedCell data hclean howner hne n)
    (by
      simpa only [x, α, globalCanonicalAllocatedCell,
        globalCanonicalAllocationSource,
        reciprocalGridCanonicalOwnedCOVCellSource,
        localCOVCellSource] using
        globalCell_subset_source data hclean howner hne n)

/-- Exact cellwise physical COV for the one global canonical allocation. -/
theorem integralOn_globalCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellChart data hclean
        (globalCanonicalAllocationCenters data hclean howner hne n :
          NSRSAmbient d)
        (canonicalTargetToAmbient data hclean
          (globalCanonicalAllocationCenters data hclean howner hne n)) ''
        globalCanonicalAllocatedCell data hclean howner hne n, g w =
      ∫ z in globalCanonicalAllocatedCell data hclean howner hne n,
        |(localCOVCellDerivative data hclean
          (globalCanonicalAllocationCenters data hclean howner hne n)
          (canonicalTargetToAmbient data hclean
            (globalCanonicalAllocationCenters data hclean howner hne n)) z).det| *
          g (localCOVCellChart data hclean
            (globalCanonicalAllocationCenters data hclean howner hne n)
            (canonicalTargetToAmbient data hclean
              (globalCanonicalAllocationCenters data hclean howner hne n)) z) := by
  let z := globalCanonicalAllocationCenters data hclean howner hne n
  let x : data.stratum (chosenStratumOfZeroFibre data z) :=
    ⟨(z : NSRSAmbient d), mem_chosenStratumOfZeroFibre data z⟩
  let α := chosenStratumOfZeroFibre data z
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  exact integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
    data hclean howner α x
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
    hcert
    (cell := globalCanonicalAllocatedCell data hclean howner hne n)
    (measurableSet_globalCanonicalAllocatedCell data hclean howner hne n)
    (by
      simpa only [x, α, globalCanonicalAllocatedCell,
        globalCanonicalAllocationSource,
        reciprocalGridCanonicalOwnedCOVCellSource,
        localCOVCellSource] using
        globalCell_subset_source data hclean howner hne n)
    g

end
end VPSP.N2GlobalCanonicalSubcellCOVAssembly20260925

#print axioms VPSP.N2GlobalCanonicalSubcellCOVAssembly20260925.measurableSet_globalCanonicalAllocatedCell_chart_image
#print axioms VPSP.N2GlobalCanonicalSubcellCOVAssembly20260925.integralOn_globalCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative
