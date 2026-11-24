import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetCOV20260927
import Research.NoiseSelectedRectification.N2PeriodicSharpSheetSelectedBudget20260927

/-!
The explicit nonlinear chart is applied to the *same physical points* as
the original disjointified canonical allocation, after restriction to the
open physical sheet strip. No equality of the old and new chart images is
asserted.
-/

namespace VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927

open Set Metric MeasureTheory Filter
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSPeriodicP1Calibration

noncomputable section

/-- The original selected sheet cell, restricted only to the open strip on
which the explicit nonlinear residual chart is one-to-one. -/
def originalSelectedOpenSheetCell
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicSelectedSheetCell hnonescape hne n ∩ nonlinearSheetSource

theorem originalSelectedOpenSheetCell_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (originalSelectedOpenSheetCell hnonescape hne n) := by
  exact (((measurableSet_nearLevelCanonicalAllocatedCell _ _ _ hnonescape hne n).preimage
    measurableEmbedding_pairToPlane.measurable).inter measurableSet_periodicSheetTube).inter
      nonlinearSheetSource_isOpen.measurableSet

theorem originalSelectedOpenSheetCell_pairwise_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (originalSelectedOpenSheetCell hnonescape hne)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hij)
      hzi.1.1 hzj.1.1

/-- The only points removed from the original closed sheet tube are its two
horizontal boundary lines. They have planar Lebesgue measure zero. -/
theorem nonlinearSheetSource_ae_eq_periodicSheetTube :
    nonlinearSheetSource =ᵐ[(volume : Measure (ℝ × ℝ))] periodicSheetTube := by
  have hopen : nonlinearSheetSource =
      (Set.univ ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext z
    simp only [nonlinearSheetSource, mem_setOf_eq, mem_prod, mem_univ, true_and,
      mem_Ioo, abs_lt]
  rw [hopen, periodicSheetTube]
  exact Measure.set_prod_ae_eq (EventuallyEq.refl _ _)
    (Ioo_ae_eq_Icc : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) =ᵐ[volume]
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2))

/-- Restricting the *original* selected sheet allocation to the explicit
open COV source does not change any physical integral. This is an a.e.
bridge on the same owner labels, not an equality of chart images. -/
theorem originalSelectedOpenSheetCell_integral_eq_original
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (g : ℝ × ℝ → ℝ) :
    (∫ z in originalSelectedOpenSheetCell hnonescape hne n, g z) =
      ∫ z in periodicSelectedSheetCell hnonescape hne n, g z := by
  let C : Set (ℝ × ℝ) := periodicSelectedSheetCell hnonescape hne n
  have hC : C ⊆ periodicSheetTube := Set.inter_subset_right
  have hae : originalSelectedOpenSheetCell hnonescape hne n =ᵐ[volume] C := by
    change (C ∩ nonlinearSheetSource : Set (ℝ × ℝ)) =ᵐ[volume] C
    convert (ae_eq_refl C).inter
      nonlinearSheetSource_ae_eq_periodicSheetTube using 1
    exact (Set.inter_eq_left.mpr hC).symm
  exact setIntegral_congr_set hae

/-- The exact nonlinear COV formula now holds on each original selected
allocation cell's open-sheet portion, with its actual physical points and
the new chart's genuine determinant. This changes no owner labels. -/
theorem originalSelectedOpenSheetCell_nonlinearCOV
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (g : ℝ × ℝ → ℝ) :
    ∫ w in nonlinearSheetChart '' originalSelectedOpenSheetCell hnonescape hne n,
        g w =
      ∫ z in originalSelectedOpenSheetCell hnonescape hne n,
        |(fderiv ℝ nonlinearSheetChart z).det| *
          g (nonlinearSheetChart z) := by
  exact nonlinearSheetChart_integralOn_image_eq _
    (originalSelectedOpenSheetCell_measurable hnonescape hne n)
    Set.inter_subset_right g

/-- Each actual selected owner cell has a Borel image under the new
nonlinear chart. -/
theorem originalSelectedOpenSheetCell_nonlinearImage_measurable
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    MeasurableSet (nonlinearSheetChart ''
      originalSelectedOpenSheetCell hnonescape hne n) := by
  exact measurable_image_of_fderivWithin
    (originalSelectedOpenSheetCell_measurable hnonescape hne n)
    (fun z _ => (nonlinearSheetChart_hasFDerivAt z).hasFDerivWithinAt)
    (nonlinearSheetChart_injOn.mono Set.inter_subset_right)

/-- Because the explicit chart is injective on the *whole* sheet strip,
images of different original selected owner cells remain disjoint. There is
no hidden image multiplicity within this sheet branch. -/
theorem originalSelectedOpenSheetCell_nonlinearImages_pairwise_disjoint
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Pairwise (Function.onFun Disjoint
      (fun n => nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hwi hwj
  obtain ⟨x, hxi, rfl⟩ := hwi
  obtain ⟨y, hyj, hxy⟩ := hwj
  have hsame : x = y := nonlinearSheetChart_injOn hxi.2 hyj.2 hxy.symm
  subst y
  exact Set.disjoint_left.mp
    (originalSelectedOpenSheetCell_pairwise_disjoint hnonescape hne hij)
      hxi hyj

/-- Countable image-side reassembly has multiplicity one for the original
selected sheet owners, provided the tested image density is integrable. -/
theorem originalSelectedOpenSheetCell_nonlinearImage_integral_tsum
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g volume) :
    (∑' n : ℕ, ∫ w in nonlinearSheetChart ''
      originalSelectedOpenSheetCell hnonescape hne n, g w) =
      ∫ w in ⋃ n : ℕ, nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n, g w := by
  exact (integral_iUnion
    (fun n => originalSelectedOpenSheetCell_nonlinearImage_measurable hnonescape hne n)
    (originalSelectedOpenSheetCell_nonlinearImages_pairwise_disjoint hnonescape hne)
    hg.integrableOn).symm

/-- A same-allocation exact COV identity: the source integral is over the
original selected sheet cell, with no open-strip truncation visible in the
integral, since the removed boundary is Lebesgue-null. -/
theorem originalSelectedSheetCell_nonlinearCOV_same_allocation
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (g : ℝ × ℝ → ℝ) :
    (∫ z in periodicSelectedSheetCell hnonescape hne n,
        |(fderiv ℝ nonlinearSheetChart z).det| *
          g (nonlinearSheetChart z)) =
      ∫ w in nonlinearSheetChart '' originalSelectedOpenSheetCell hnonescape hne n,
        g w := by
  rw [← originalSelectedOpenSheetCell_integral_eq_original hnonescape hne n]
  exact (originalSelectedOpenSheetCell_nonlinearCOV hnonescape hne n g).symm

/-- The same original-cell COV bridge with the explicit Jacobian
`1-2y`. The formula remains valid although the original closed sheet tube
contains two boundary lines where that scalar need not equal the absolute
determinant everywhere; those lines are Lebesgue-null. -/
theorem originalSelectedSheetCell_nonlinearCOV_explicit_jacobian
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (g : ℝ × ℝ → ℝ) :
    (∫ z in periodicSelectedSheetCell hnonescape hne n,
        (1 - 2 * z.2) * g (nonlinearSheetChart z)) =
      ∫ w in nonlinearSheetChart '' originalSelectedOpenSheetCell hnonescape hne n,
        g w := by
  rw [← originalSelectedOpenSheetCell_integral_eq_original hnonescape hne n]
  exact (nonlinearSheetChart_integralOn_image_eq_explicit _
    (originalSelectedOpenSheetCell_measurable hnonescape hne n)
    Set.inter_subset_right g).symm

/-- The open-sheet restriction commutes with the literal countable
disjointified allocation: no replacement enumeration is hidden here. -/
theorem originalSelectedOpenSheetCell_union_eq
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ n : ℕ, originalSelectedOpenSheetCell hnonescape hne n) =
      (⋃ n : ℕ, periodicSelectedSheetCell hnonescape hne n) ∩
        nonlinearSheetSource := by
  ext z
  simp only [originalSelectedOpenSheetCell, mem_iUnion, mem_inter_iff]
  aesop

end
end VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927

#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedOpenSheetCell_nonlinearCOV
#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedSheetCell_nonlinearCOV_same_allocation
#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedSheetCell_nonlinearCOV_explicit_jacobian
#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedOpenSheetCell_nonlinearImages_pairwise_disjoint
#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedOpenSheetCell_nonlinearImage_integral_tsum
#print axioms VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927.originalSelectedOpenSheetCell_union_eq
