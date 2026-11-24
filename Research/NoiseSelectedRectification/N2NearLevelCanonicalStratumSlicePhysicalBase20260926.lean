import Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface
import Research.NoiseSelectedRectification.P2NSRSPhysicalBaseIncidence

/-!
# Zero-fibre identification for promoted labelled slices

A promoted near-level allocation cell is ambient and may contain nonzero
normal points.  Its labelled stratum slice is different: the existing frozen
Gram interface proves that it is exactly the zero-fibre restriction.  This
file exposes that identity through the physical-base API and feeds it into
the already checked square-COV formula.  No Hausdorff/coarea theorem is
introduced here; that remains an explicit external analytic boundary.
-/

namespace VPSP.N2NearLevelCanonicalStratumSlicePhysicalBase20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalBorelSubcellCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalCellCover

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The labelled promoted slice is already on the literal target fibre, so its
physical base (ambient cell intersected with the target fibre) is itself. -/
theorem canonicalOwnedPhysicalBase_nearLevelCanonicalAllocatedStratumSlice_eq_self
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n) =
      nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n := by
  unfold canonicalOwnedPhysicalBase nearLevelCanonicalAllocatedStratumSlice
  ext z
  constructor
  · intro hz
    have hzcell : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := hz.1.1
    have hzstratum : z ∈ data.stratum
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) := by
      apply (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n hzcell).mp
      exact hz.2
    exact ⟨hzcell, hzstratum⟩
  · intro hz
    have hzcell : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := hz.1
    have hzforward := (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n hzcell).mpr hz.2
    have hzstratum := (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n hzcell).mp hzforward
    exact ⟨hz, hzforward⟩

/-- Square COV remains valid after replacing an allocated ambient cell by its
literal labelled zero-fibre slice.  The source inclusion is inherited from
that of the ambient cell; this is the strongest chart-image statement
available without an external Hausdorff/coarea bridge. -/
theorem integralOn_nearLevelCanonicalAllocatedStratumSlice_chart_image_eq_integralOn_actualDerivative
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in localCOVCellChart data hclean
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)) ''
        nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n, g w =
      ∫ z in nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n,
        |(localCOVCellDerivative data hclean
          (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)) z).det| *
          g (localCOVCellChart data hclean
            (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)) z) := by
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x : data.stratum α :=
    nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  have hcert : IsCanonicalOwnedCOVCell data hclean α x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner α x : ℝ) + 1)) :=
    reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner α x
  exact integralOn_canonicalOwnedCOVCellChart_image_eq_integralOn_actualDerivative_of_subset
    data hclean howner α x _ _ hcert
    (cell := nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n)
    (measurableSet_nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n)
    (by
      intro z hz
      exact nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
        data hclean howner hnonescape hne n hz.1)
    g

end
end VPSP.N2NearLevelCanonicalStratumSlicePhysicalBase20260926

#print axioms VPSP.N2NearLevelCanonicalStratumSlicePhysicalBase20260926.canonicalOwnedPhysicalBase_nearLevelCanonicalAllocatedStratumSlice_eq_self
#print axioms VPSP.N2NearLevelCanonicalStratumSlicePhysicalBase20260926.integralOn_nearLevelCanonicalAllocatedStratumSlice_chart_image_eq_integralOn_actualDerivative
