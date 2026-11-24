import Research.NoiseSelectedRectification.N2PhysicalImageIntegralDomination20260926
import Research.NoiseSelectedRectification.N2PhysicalImageNullFromEmbeddingAC20260926
import Research.NoiseSelectedRectification.N3SingleCellRatioCaller20260926

/-!
# Route-A certified-cell transport and ratio interface

This module is the shortest verified Route-A composition.  A measurable
embedding together with an explicit target-measure domination certificate gives
one physical cell integral bound.  Independently, the same certified cell may
be consumed by the finite-head ratio theorem once the cemetery and cell limits
are supplied.  The two conclusions are returned together, while all geometric
and limiting caller hypotheses remain explicit.

The result is deliberately a certified-cell theorem: it does not identify a
Hausdorff/coarea measure, construct a physical NSR allocation, or close the
generic N6 theorem.
-/
namespace VPSP.N2N3CertifiedCellTransportRatio20260926

open Set MeasureTheory Filter Topology
open VPSP.N2PhysicalImageIntegralDomination20260926
open VPSP.N3SingleCellRatioCaller20260926

/-- Route-A certified-cell composition.  The first conjunct is quantitative
image transport under `ν ≤ C • map f μ`; the second is the one-cell posterior
ratio limit.  These are joined only after every certificate and every
finite-head/cemetery limit is made an explicit premise.
-/
theorem certified_cell_transport_bound_and_ratio
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : MeasurableEmbedding f)
    (μ : Measure α) (ν : Measure β) (C : ENNReal)
    (hν : ν ≤ C • Measure.map f μ)
    (hνmap : ν ≪ Measure.map f μ)
    {s : Set α} (hs : MeasurableSet s)
    (hμzero : μ s = 0)
    {g : β → ENNReal} (hg : Measurable g)
    {κ : Type*} {l : Filter κ}
    (fullNum fullDen cemeteryNum cemeteryDen : κ → ℝ)
    (cellNum cellDen : ℕ → κ → ℝ) (n : ℕ)
    (cellNumLimit cellDenLimit : ℕ → ℝ)
    (cemeteryNumLimit cemeteryDenLimit : ℝ)
    (hnum_id : ∀ᶠ x in l,
      fullNum x = cellNum n x + cemeteryNum x)
    (hden_id : ∀ᶠ x in l,
      fullDen x = cellDen n x + cemeteryDen x)
    (hcellNum : Tendsto (cellNum n) l (𝓝 (cellNumLimit n)))
    (hcellDen : Tendsto (cellDen n) l (𝓝 (cellDenLimit n)))
    (hcemNum : Tendsto cemeteryNum l (𝓝 cemeteryNumLimit))
    (hcemDen : Tendsto cemeteryDen l (𝓝 cemeteryDenLimit))
    (hden_ne : cellDenLimit n + cemeteryDenLimit ≠ 0) :
    ν (f '' s) = 0 ∧
    (∫⁻ y, g y ∂(ν.restrict (f '' s))) ≤
        C * (∫⁻ x, g (f x) ∂(μ.restrict s)) ∧
      Tendsto (fun x => fullNum x / fullDen x) l
        (𝓝 ((cellNumLimit n + cemeteryNumLimit) /
          (cellDenLimit n + cemeteryDenLimit))) := by
  refine ⟨VPSP.N2PhysicalImageNullFromEmbeddingAC20260926.physical_image_null_of_embedding_absolutelyContinuous
    f hf μ ν hνmap hs hμzero, ?_⟩
  constructor
  · exact lintegral_image_le_const_mul_pullback f hf μ ν C hν hs hg
  · exact tendsto_single_cell_ratio_of_cemetery_limits
      fullNum fullDen cemeteryNum cemeteryDen cellNum cellDen n
      cellNumLimit cellDenLimit cemeteryNumLimit cemeteryDenLimit
      hnum_id hden_id hcellNum hcellDen hcemNum hcemDen hden_ne

end VPSP.N2N3CertifiedCellTransportRatio20260926

#print axioms VPSP.N2N3CertifiedCellTransportRatio20260926.certified_cell_transport_bound_and_ratio
