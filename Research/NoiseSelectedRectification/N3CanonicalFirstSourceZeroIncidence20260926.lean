import Research.NoiseSelectedRectification.N3SelectedCellInteriorRectangle20260926

/-!
# An unconditional zero-stratum point in the first canonical source

The Lindelof enumeration may choose an off-fibre near-level point.  Its
canonical source is nevertheless a ball centred at a point of a literal
zero-fibre stratum.  At allocation index zero this centre is an interior
point of the actual selected cell, giving a genuine positive evidence floor.
-/

namespace VPSP.N3CanonicalFirstSourceZeroIncidence20260926

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N3SelectedCellInteriorRectangle20260926

noncomputable section

/-- The chosen first source is centred on an actual stratum point, regardless
of whether the enumerated near-level point is itself on the fibre. -/
theorem exists_zero_stratum_point_in_first_source
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    ∃ (alpha : ι) (x : NSRSAmbient d),
      x ∈ data.stratum alpha ∧
      x ∈ nearLevelCanonicalAllocationSource data hclean howner hnonescape hne 0 := by
  let z := nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne 0
  let i := chosenCanonicalSourceIndex data hclean howner z
    ((Classical.choose_spec hnonescape).2 z z.property)
  refine ⟨i.1, i.2, i.2.property, ?_⟩
  change (i.2 : NSRSAmbient d) ∈ canonicalSourceOfIndex data hclean howner i
  exact mem_reciprocalGridCanonicalOwnedCOVCellSource
    data hclean howner i.1 i.2

/-- The first selected cell of the literal promoted allocation has a clean
zero-fibre point in its interior. -/
theorem exists_zero_stratum_point_in_first_cell_interior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    ∃ (alpha : ι) (x : NSRSAmbient d),
      x ∈ data.stratum alpha ∧
      x ∈ interior (nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne 0) := by
  obtain ⟨alpha, x, hx, hsource⟩ :=
    exists_zero_stratum_point_in_first_source data hclean howner hnonescape hne
  exact ⟨alpha, x, hx,
    selectedCell_mem_interior_of_avoids_predecessor_closures
      data hclean howner hnonescape hne 0 hsource (by simp)⟩

/-- Unconditional first-cell positive floor, at the normal rank of its
actual zero-stratum centre. -/
theorem exists_first_selectedCell_positive_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu) :
    ∃ (alpha : ι) (x : NSRSAmbient d) (c : ℝ),
      x ∈ data.stratum alpha ∧ 0 < c ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        c ≤ (∫ z in nearLevelCanonicalAllocatedCell
          data hclean howner hnonescape hne 0,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ data.normalRank x) := by
  obtain ⟨alpha, x, hx, hsource⟩ :=
    exists_zero_stratum_point_in_first_source data hclean howner hnonescape hne
  obtain ⟨c, hc, hfloor⟩ :=
    exists_first_selectedCell_positive_floor_of_zero_stratum_incidence
      hclean howner hnonescape hne prior alpha hx hsource
  exact ⟨alpha, x, c, hx, hc, hfloor⟩

end
end VPSP.N3CanonicalFirstSourceZeroIncidence20260926

#print axioms VPSP.N3CanonicalFirstSourceZeroIncidence20260926.exists_zero_stratum_point_in_first_source
#print axioms VPSP.N3CanonicalFirstSourceZeroIncidence20260926.exists_zero_stratum_point_in_first_cell_interior
#print axioms VPSP.N3CanonicalFirstSourceZeroIncidence20260926.exists_first_selectedCell_positive_floor
