import Research.NoiseSelectedRectification.G1_2AmbientBallRestrictedLocalActualSection20260921
import Research.NoiseSelectedRectification.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

/-!
# Local fixed-rank canonical-slice area certificate

This atom joins two independent local facts at one literal zero-fibre anchor:
the ambient-ball actual-slice area formula and the Borel fixed-rank/canonical
slice localization.  The localization is explicitly shrunk into the certified
ambient ball, so its displayed Hausdorff measure has an exact normal-Gram
representation.  It does not assert that this localized piece has positive
area or that it exhausts an allocated cell.
-/

namespace VPSP.G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2AmbientBallRestrictedLocalActualSection20260921
open VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- At a zero-fibre stratum anchor, a literal local/canonical zero-slice has a
Borel fixed-normal-rank subpiece inside one certified ambient ball.  That
subpiece is exactly an image of a measurable actual tangent cell and its
intrinsic Hausdorff measure equals the normal-Gram integral.  No nonemptiness
or lower bound is inferred. -/
theorem exists_fixedRankLocalized_commonCanonicalZeroSlice_area_certificate
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.zeroFibre)
    (hx : (x : NSRSAmbient d) ∈ data.stratum alpha)
    (cell : Set (NSRSAmbient d)) (k : ℕ) (hcell : MeasurableSet cell) :
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r s ε : ℝ, 0 < r ∧ 0 < s ∧ 0 < ε ∧
      ∃ V : Set (NSRSAmbient d), IsOpen V ∧ (x : NSRSAmbient d) ∈ V ∧
        let actualSlice := cell ∩
          nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
            data.zeroFibre
        let B := actualSlice ∩ V ∩
          {z | data.normalRank z = data.normalRank (x : NSRSAmbient d)}
        MeasurableSet B ∧
        B ⊆ Metric.ball (x : NSRSAmbient d) ε ∩ data.zeroFibre ∧
        B ⊆ nearLevelCanonicalAllocatedStratumSlice
          data hclean howner hnonescape hne k ∧
        ∃ tangentCell : Set
          ((fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
            (x : NSRSAmbient d)).toLinearMap.ker),
          MeasurableSet tangentCell ∧
          actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell = B ∧
          Measure.euclideanHausdorffMeasure n B =
            ∫⁻ t in tangentCell, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
                ((euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
                  (x : NSRSAmbient d)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, s, ε, hr, hs, hε, _hcompact, _hCmeas, _htarget, _hBmeas, hcert⟩ :=
    exists_owned_ambient_ball_restricted_local_section_graph_area
      data hclean howner alpha hx
  have hballWithin : Metric.ball (x : NSRSAmbient d) ε ∈
      𝓝[{z | data.normalRank z = data.normalRank (x : NSRSAmbient d)}]
        (x : NSRSAmbient d) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨V, hVopen, hxV, hBmeas, hBball, hBslice⟩ :=
    exists_borel_fixedRankLocalized_commonCanonicalZeroSlice
      data hclean howner hnonescape hne (x : NSRSAmbient d) cell
      (Metric.ball (x : NSRSAmbient d) ε) k hballWithin hcell
  refine ⟨r, s, ε, hr, hs, hε, V, hVopen, hxV, hBmeas, ?_, hBslice, ?_⟩
  · intro z hz
    exact ⟨hBball hz, hz.1.1.2⟩
  · obtain ⟨tangentCell, htmeas, _htsub, _htC, hback, hfwd, harea⟩ :=
      hcert _ hBmeas (by
        intro z hz
        exact ⟨hBball hz, hz.1.1.2⟩)
    refine ⟨tangentCell, htmeas, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact hfwd t ht
      · intro hz
        rcases hback z hz with ⟨t, ht, htz⟩
        exact ⟨t, ht, htz⟩
    · rw [← show actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell =
        (cell ∩ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
          data.zeroFibre) ∩ V ∩
          {z | data.normalRank z = data.normalRank (x : NSRSAmbient d)} from by
          ext z
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact hfwd t ht
          · intro hz
            rcases hback z hz with ⟨t, ht, htz⟩
            exact ⟨t, ht, htz⟩]
      exact harea.2

end
end VPSP.G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923

#print axioms VPSP.G2_2FixedRankLocalizedCanonicalSliceAreaCertificate20260923.exists_fixedRankLocalized_commonCanonicalZeroSlice_area_certificate
