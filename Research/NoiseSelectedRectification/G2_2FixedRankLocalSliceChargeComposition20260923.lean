import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923
import Research.NoiseSelectedRectification.G2_2RefinedCanonicalSliceIntersection20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

/-!
# Fixed-anchor local area-to-canonical-charge composition

This is the exact common domain of the local `G_q` floor and the canonical
slice-charge lower bound.  The local cell and the allocation are not silently
identified: the supplied actual slice is their literal zero-fibre
intersection.  A separate containment in the local floor set and a supplied
Hausdorff-area identity remain explicit.
-/

namespace VPSP.G2_2FixedRankLocalSliceChargeComposition20260923

open Filter Topology Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.G2_2RefinedCanonicalSliceIntersection20260923
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- At a literal stratum anchor, any nonempty actual slice which is exactly
one local-cell/canonical-cell zero-fibre intersection obtains a positive
canonical charge lower bound from its Hausdorff area.  The caller must still
show that the slice lies in the local floor set `U`; `U ∈ 𝓝[rank locus] x`
does not supply that containment for an independently constructed slice. -/
theorem exists_fixedRankLocal_actualSliceArea_charge_lower_bound
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (alpha : ι) (x : data.zeroFibre)
    (hx : (x : NSRSAmbient d) ∈ data.stratum alpha)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (cell : Set (NSRSAmbient d))
    (hcell : cell ⊆ refinedSourceWindowNeighborhood data hclean howner commonWindow x) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ U : Set (NSRSAmbient d),
      U ∈ 𝓝[{z | data.normalRank z = data.normalRank (x : NSRSAmbient d)}] (x : NSRSAmbient d) ∧
      ∀ (k n : ℕ) (actualSlice : Set (NSRSAmbient d)) (localArea : ℝ≥0∞),
        actualSlice = cell ∩
            nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
              data.zeroFibre →
        actualSlice ⊆ U → actualSlice.Nonempty →
        stratumDim (chosenStratumOfZeroFibre data x) = n →
        Measure.euclideanHausdorffMeasure n actualSlice = localArea →
        c * localArea ≤ sliceCharge q data hclean howner hnonescape hne stratumDim k := by
  rcases exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor
    q data hclean alpha x hx with ⟨c, hc, U, hU, hfloor⟩
  refine ⟨c, hc, U, hU, ?_⟩
  intro k n actualSlice localArea hslice hactualU hactualne hdimAnchor harea
  have hcommon : (cell ∩
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
        data.zeroFibre).Nonempty := by
    rw [← hslice]
    exact hactualne
  have hlabels : chosenStratumOfZeroFibre data x =
      nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k :=
    anchorLabel_eq_canonicalLabel_of_nonempty_common_zeroSubcell
      data hclean howner hnonescape hne commonWindow x cell hcell k hcommon
  have hdim : stratumDim (nearLevelCanonicalAllocationLabel
      data hclean howner hnonescape hne k) = n := by
    rw [← hlabels]
    exact hdimAnchor
  have hsub : actualSlice ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k := by
    rw [hslice, localCell_inter_canonicalCell_inter_zeroFibre_eq_inter_slice]
    exact inter_subset_right
  exact ennreal_mul_actualSliceArea_le_sliceCharge q data hclean howner hnonescape hne
    stratumDim k n actualSlice hsub c localArea
    (fun z hz => hfloor z (hactualU hz)) hdim harea

end
end VPSP.G2_2FixedRankLocalSliceChargeComposition20260923

#print axioms VPSP.G2_2FixedRankLocalSliceChargeComposition20260923.exists_fixedRankLocal_actualSliceArea_charge_lower_bound
