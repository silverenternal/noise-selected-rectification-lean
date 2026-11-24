import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923
import Research.NoiseSelectedRectification.G2_2RefinedCanonicalSliceIntersection20260923
import Research.NoiseSelectedRectification.P2NSRSNormalRankBorelPartition20260921

/-!
# Fixed-rank localization of canonical zero-slice intersections

A density floor obtained in `𝓝[s] x` applies only after the physical slice is
restricted to the same rank locus `s`.  This atom makes that restriction
literal.  It proves Borelness and containment in the relative neighbourhood;
it does not claim that an unlocalized local zero slice has fixed rank, nor
that restriction preserves its numerical Hausdorff mass.
-/

namespace VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

open Filter Topology Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSGlobalPhysicalCover VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2RefinedCanonicalSliceIntersection20260923
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.P2NSRSNormalRankBorelPartition20260921

noncomputable section

/-- Every relative neighbourhood contains the intersection of its relative
locus with an ambient open neighbourhood of the anchor. -/
theorem exists_open_inter_subset_of_mem_nhdsWithin
    {X : Type*} [TopologicalSpace X] (s U : Set X) (x : X)
    (hU : U ∈ 𝓝[s] x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ s ⊆ U := by
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hsub⟩
  rcases mem_nhds_iff.mp hV with ⟨W, hWsub, hWopen, hxW⟩
  refine ⟨W, hWopen, hxW, ?_⟩
  intro z hz
  exact hsub ⟨hWsub hz.1, hz.2⟩

/-- If a slice has first been restricted to the anchor's actual rank locus,
an ambient open shrink puts it inside any supplied relative neighbourhood. -/
theorem exists_open_fixedRankSlice_subset_relativeNeighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d)
    (U actualSlice : Set (NSRSAmbient d))
    (hU : U ∈ 𝓝[{z | data.normalRank z = data.normalRank x}] x) :
    ∃ V : Set (NSRSAmbient d), IsOpen V ∧ x ∈ V ∧
      actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} ⊆ U := by
  rcases exists_open_inter_subset_of_mem_nhdsWithin
    {z | data.normalRank z = data.normalRank x} U x hU with ⟨V, hVopen, hxV, hVsub⟩
  refine ⟨V, hVopen, hxV, ?_⟩
  intro z hz
  exact hVsub ⟨hz.1.2, hz.2⟩


/-- The localization retains the anchor whenever that anchor belonged to the
original slice.  This supplies nonemptiness, but deliberately does not infer
positive Hausdorff mass in a positive dimension. -/
theorem mem_fixedRankLocalized_actualSlice_of_mem
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d)
    (actualSlice V : Set (NSRSAmbient d))
    (hx : x ∈ actualSlice) (hxV : x ∈ V) :
    x ∈ actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} :=
  ⟨⟨hx, hxV⟩, rfl⟩

/-- The rank-localized portion of a Borel actual slice is Borel.  This uses
actual rank-level Borelness, so it does not treat a relative neighbourhood as
an ambient Borel set. -/
theorem measurableSet_fixedRankLocalized_actualSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (actualSlice V : Set (NSRSAmbient d))
    (hactual : MeasurableSet actualSlice) (hV : IsOpen V) :
    MeasurableSet (actualSlice ∩ V ∩
      {z | data.normalRank z = data.normalRank x}) := by
  exact ((hactual.inter hV.measurableSet).inter
    (measurableSet_normalRankLevel data (hclean.1.of_le (by norm_num))
      (data.normalRank x)))

/-- A local/canonical literal zero-slice intersection has a Borel,
fixed-rank-localized subpiece inside the supplied density-floor neighbourhood.
The canonical-slice containment is retained exactly. -/
theorem exists_borel_fixedRankLocalized_commonCanonicalZeroSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (x : NSRSAmbient d) (cell U : Set (NSRSAmbient d)) (k : ℕ)
    (hU : U ∈ 𝓝[{z | data.normalRank z = data.normalRank x}] x)
    (hcell : MeasurableSet cell) :
    ∃ V : Set (NSRSAmbient d), IsOpen V ∧ x ∈ V ∧
      let actualSlice := cell ∩
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
          data.zeroFibre
      MeasurableSet (actualSlice ∩ V ∩
        {z | data.normalRank z = data.normalRank x}) ∧
      actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} ⊆ U ∧
      actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} ⊆
        nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k := by
  let actualSlice := cell ∩
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩ data.zeroFibre
  rcases exists_open_fixedRankSlice_subset_relativeNeighborhood data x U actualSlice hU with
    ⟨V, hVopen, hxV, hsubU⟩
  refine ⟨V, hVopen, hxV, ?_, hsubU, ?_⟩
  · apply measurableSet_fixedRankLocalized_actualSlice data hclean x actualSlice V _ hVopen
    exact (hcell.inter
      (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k)).inter
        (by
          rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
          exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha)
  · intro z hz
    rw [localCell_inter_canonicalCell_inter_zeroFibre_eq_inter_slice] at hz
    exact hz.1.1.2


/-- The relative fixed-rank density floor can be applied to a literal Borel
subpiece of a local/canonical zero-slice intersection after an ambient-open
shrink and an explicit rank restriction.  This is a localization interface,
not an area-preservation claim: a downstream area certificate must be given
for the displayed restricted set. -/
theorem exists_localDensity_borel_fixedRankLocalized_commonCanonicalZeroSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : NSRSAmbient d) (hx : x ∈ data.stratum alpha)
    (cell : Set (NSRSAmbient d)) (k : ℕ) (hcell : MeasurableSet cell) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ U V : Set (NSRSAmbient d),
      U ∈ 𝓝[{z | data.normalRank z = data.normalRank x}] x ∧ IsOpen V ∧ x ∈ V ∧
      (∀ z ∈ U, c ≤ ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)) ∧
      let actualSlice := cell ∩
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
          data.zeroFibre
      MeasurableSet (actualSlice ∩ V ∩
        {z | data.normalRank z = data.normalRank x}) ∧
      actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} ⊆ U ∧
      actualSlice ∩ V ∩ {z | data.normalRank z = data.normalRank x} ⊆
        nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k := by
  rcases exists_local_rankLocus_ennreal_density_floor_at_stratum_anchor
    q data hclean alpha x hx with ⟨c, hc, U, hU, hfloor⟩
  rcases exists_borel_fixedRankLocalized_commonCanonicalZeroSlice
    data hclean howner hnonescape hne x cell U k hU hcell with
    ⟨V, hVopen, hxV, hmeas, hsubU, hsubSlice⟩
  exact ⟨c, hc, U, V, hU, hVopen, hxV, hfloor, hmeas, hsubU, hsubSlice⟩

end
end VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923

#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.exists_open_inter_subset_of_mem_nhdsWithin
#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.exists_open_fixedRankSlice_subset_relativeNeighborhood
#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.mem_fixedRankLocalized_actualSlice_of_mem
#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.measurableSet_fixedRankLocalized_actualSlice
#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.exists_borel_fixedRankLocalized_commonCanonicalZeroSlice
#print axioms VPSP.G2_2FixedRankRelativeNeighborhoodSliceLocalization20260923.exists_localDensity_borel_fixedRankLocalized_commonCanonicalZeroSlice
