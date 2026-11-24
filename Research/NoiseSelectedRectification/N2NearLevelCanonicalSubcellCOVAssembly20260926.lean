import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface
import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV
import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-!
# Cellwise square COV for the promoted near-level allocation

The promoted cells are disjointified measurable subcells of the exact
reciprocal-grid source selected by the same allocation index.  This file
instantiates the existing Borel-subcell COV theorem on those *actual* cells.
It proves measurable chart images and the exact ambient determinant formula;
it does not turn them into Hausdorff slice images or supply the missing normal
transport/G_q majorant.
-/

namespace VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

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
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalBorelSubcellCOV

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

private theorem nearLevelCell_subset_source
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
      reciprocalGridCanonicalOwnedCOVCellSource data hclean howner
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) := by
  simpa only [nearLevelCanonicalAllocationSource_eq_canonicalSourceOfIndex,
    nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
    nearLevelCanonicalAllocationBase, canonicalSourceOfIndex,
    reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource] using
    (nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n)

theorem measurableSet_nearLevelCanonicalAllocatedCell_chart_image
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet
      (localCOVCellChart data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
          NSRSAmbient d)
        (canonicalTargetToAmbient data hclean
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
            NSRSAmbient d)) ''
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α :=
    nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  exact measurableSet_canonicalOwnedCOVCellChart_image_of_subset
    data hclean howner α x _ _ hcert
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (by
      simpa only [x, α, reciprocalGridCanonicalOwnedCOVCellSource,
        localCOVCellSource] using nearLevelCell_subset_source
        data hclean howner hnonescape hne n)

theorem integralOn_nearLevelCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellChart data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
          NSRSAmbient d)
        (canonicalTargetToAmbient data hclean
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
            NSRSAmbient d)) ''
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n, g w =
      ∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        |(localCOVCellDerivative data hclean
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
            NSRSAmbient d)
          (canonicalTargetToAmbient data hclean
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
              NSRSAmbient d)) z).det| *
          g (localCOVCellChart data hclean
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
              NSRSAmbient d)
            (canonicalTargetToAmbient data hclean
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
                NSRSAmbient d)) z) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α :=
    nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  exact integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
    data hclean howner α x _ _ hcert
    (cell := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (by
      simpa only [x, α, reciprocalGridCanonicalOwnedCOVCellSource,
        localCOVCellSource] using nearLevelCell_subset_source
        data hclean howner hnonescape hne n)
    g

end
end VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

#print axioms VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
#print axioms VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.integralOn_nearLevelCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative
