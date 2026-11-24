import Research.NoiseSelectedRectification.G2_2ActualSliceTangentBallOccupancy20260923
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Raw canonical-source interior at zero-fibre anchors

Before least-index disjointification, the canonical source selected at each
near-level point is open and contains that point.  At a literal zero-fibre
anchor this yields an actual tangent ball whose image stays inside one *raw*
canonical source and the literal zero fibre.  It does not yield containment in
a disjointified canonical child, so it cannot by itself lower-bound
`sliceCharge`.
-/

namespace VPSP.G2_2RawCanonicalSourceInterior20260923

open Filter Metric Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G2_2ActualSliceTangentBallOccupancy20260923

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Every literal zero-fibre anchor has a raw canonical COV source with real
ambient interior.  The source is intentionally pre-allocation: the later
Borel least-index subtraction can remove this interior. -/
theorem exists_rawCanonicalSource_ambientBall_at_zeroFibre
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (x : data.zeroFibre) :
    ∃ V : Set (NSRSAmbient d), IsOpen V ∧ (x : NSRSAmbient d) ∈ V ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (x : NSRSAmbient d) ε ⊆ V := by
  let xn : residualNearLevelSet data (Classical.choose hnonescape) := ⟨x, by
    change ‖data.residual (x : NSRSAmbient d)‖ < Classical.choose hnonescape
    rw [x.property]
    simpa using (Classical.choose_spec hnonescape).1⟩
  let V := nearLevelCanonicalSource data hclean howner hnonescape xn
  have hopen : IsOpen V :=
    isOpen_nearLevelCanonicalSource data hclean howner hnonescape xn
  have hmem : (x : NSRSAmbient d) ∈ V :=
    mem_nearLevelCanonicalSource data hclean howner hnonescape xn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  exact ⟨V, hopen, hmem, ε, hε, hball⟩

end
end VPSP.G2_2RawCanonicalSourceInterior20260923

#print axioms VPSP.G2_2RawCanonicalSourceInterior20260923.exists_rawCanonicalSource_ambientBall_at_zeroFibre
