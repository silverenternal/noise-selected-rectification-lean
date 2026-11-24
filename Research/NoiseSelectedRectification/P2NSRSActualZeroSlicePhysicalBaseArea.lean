import Research.NoiseSelectedRectification.P2ActualTangentSliceArea
import Research.NoiseSelectedRectification.P2NSRSPhysicalBaseIncidence

/-!
# Actual zero-slice physical-base Hausdorff area

The checked fixed-level area formula applies to the literal image of the
actual inverse slice.  This module identifies that image with its own
`canonicalOwnedPhysicalBase`, so the formula is an actual physical-base
Hausdorff identity rather than a coordinate-image proxy.  It is local to one
owned source and one tangent ball; it supplies neither a cover of an allocated
region nor a general coarea theorem.
-/

namespace VPSP.P2NSRSActualZeroSlicePhysicalBaseArea

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- The local fixed-level formula is an identity for the literal physical
base of the actual zero-slice image.  Thus it can serve as a local area
identification in a later countable physical-base aggregation once a caller
has proved that its allocated pieces are such images. -/
theorem exists_owned_actualZeroSlice_physicalBase_area_formula
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      canonicalOwnedPhysicalBase data (actualZeroSlice data hclean x '' cell) =
        actualZeroSlice data hclean x '' cell ∧
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data (actualZeroSlice data hclean x '' cell)) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, _hderiv, harea⟩ :=
    exists_owned_actualZeroSlice_area_formula data hclean x howner alpha hx
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas
  obtain ⟨hstratum, hareaCell⟩ := harea cell hcell hmeas
  have hbase : canonicalOwnedPhysicalBase data (actualZeroSlice data hclean x '' cell) =
      actualZeroSlice data hclean x '' cell := by
    apply Set.Subset.antisymm
    · exact fun _ hz => hz.1
    · rintro z ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      exact forward_eq_target_of_mem_stratum data alpha (hstratum t ht)
  refine ⟨hbase, ?_⟩
  rw [hbase]
  exact hareaCell

end
end VPSP.P2NSRSActualZeroSlicePhysicalBaseArea

#print axioms VPSP.P2NSRSActualZeroSlicePhysicalBaseArea.exists_owned_actualZeroSlice_physicalBase_area_formula
