import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail
import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw

/-!
# Actual tube-allocation adapter for NSR-S

The promoted near-level allocation is already a literal, measurable,
pairwise-disjoint physical partition.  This file exposes that *same*
partition through the generic `PhysicalTubeAllocation` interface used by the
actual bounded-Lipschitz posterior assembly theorem.  It adds no cells,
epsilon-dependent cover, or posterior-side selection: the parameter is
ignored because the certified NSR-S physical allocation is fixed before the
small-noise limit.
-/

namespace VPSP.P2NSRSActualTubeAllocation

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1StratifiedActualPosteriorLaw

noncomputable section

/-- The existing promoted near-level partition, viewed as the literal
physical allocation expected by the general actual-posterior assembly. -/
def promotedPhysicalTubeAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    PhysicalTubeAllocation (NSRSAmbient d) where
  cell := fun _ n => nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  cell_measurable := by
    intro _ n
    exact measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  cell_pairwise_disjoint := by
    intro _
    exact pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  cemetery := fun _ => (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
  cemetery_eq_compl_iUnion := by
    intro _
    unfold nearLevelCanonicalAllocatedRegion
    rfl

/-- The adapter's cells are definitionally the original promoted physical
cells; this guards against an accidental second allocation in N3. -/
theorem promotedPhysicalTubeAllocation_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (epsilon : ℝ) (n : ℕ) :
    (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n =
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := rfl

/-- The adapter's cemetery is definitionally the physical complement already
controlled by the promoted residual-gap theorem. -/
theorem promotedPhysicalTubeAllocation_cemetery
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (epsilon : ℝ) :
    (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cemetery epsilon =
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := rfl

end

end VPSP.P2NSRSActualTubeAllocation

#print axioms VPSP.P2NSRSActualTubeAllocation.promotedPhysicalTubeAllocation
#print axioms VPSP.P2NSRSActualTubeAllocation.promotedPhysicalTubeAllocation_cell
#print axioms VPSP.P2NSRSActualTubeAllocation.promotedPhysicalTubeAllocation_cemetery
