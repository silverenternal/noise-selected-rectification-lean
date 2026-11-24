import Research.NoiseSelectedRectification.N2CanonicalIncidenceOccupancyTail20260927

/-! A quantitative F-side retraction certificate sends actual canonical
selected low-residual cells to their own or earlier zero-fibre owners. The
physical incidence union is charged once; no `G_q`/likelihood identity occurs. -/

namespace VPSP.N2GenericCanonicalRetractionOwnerCharge20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2CanonicalIncidenceOccupancyTail20260927
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

/-- A source-preserving zero projection is assigned by least-index selection
to the same cell or a strictly earlier one. -/
theorem canonical_projection_mem_boundaryOwnerZeroTrace
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    (n : ℕ) {z : NSRSAmbient d}
    (hz : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :
    projection z ∈ selectedBoundaryOwnerZeroTrace
      data hclean howner hnonescape hne n := by
  let U := nearLevelCanonicalAllocationSource data hclean howner hnonescape hne
  let S := nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have hpU : projection z ∈ U n := hsource n z hz
  have hpzero : projection z ∈ data.zeroFibre := hzero n z hz
  by_cases hpS : projection z ∈ S n
  · exact Or.inl (Or.inl ⟨hpS, hpzero⟩)
  · obtain ⟨k, hk, hpK⟩ :=
      exists_earlier_disjointified_owner_of_source_not_cell U n hpU hpS
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr hk, ⟨hpK, hpzero⟩⟩)

/-- A quantitative projection error bound yields matching-scale physical
incidence for the actual selected cell, including closed sublevels. -/
theorem canonical_sublevel_subset_boundaryOwnerThickening
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      dist z (projection z) ≤ kappa * ‖data.residual z‖)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      {z | ‖data.residual z‖ ≤ t} ⊆
        Metric.thickening ((kappa + 1) * t)
          (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n) := by
  intro z hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨projection z,
    canonical_projection_mem_boundaryOwnerZeroTrace data hclean howner
      hnonescape hne projection hsource hzero n hz.1, ?_⟩
  have hscale : kappa * ‖data.residual z‖ ≤ kappa * t :=
    mul_le_mul_of_nonneg_left hz.2 hkappa
  have hstrict : kappa * t < (kappa + 1) * t := by nlinarith
  exact (hdist n z hz.1).trans_lt (hscale.trans_lt hstrict)

/-- One-time measure comparison for the literal selected low-residual tail.
The incidence tube still needs an independent geometric measure bound. -/
theorem canonical_selectedTail_sublevel_measure_le_incidenceTube
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      dist z (projection z) ≤ kappa * ‖data.residual z‖)
    (mu : Measure (NSRSAmbient d)) [IsFiniteMeasure mu]
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    mu.real (allocatedTail
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N ∩
      {z | ‖data.residual z‖ ≤ t}) ≤
    mu.real (selectedIncidenceTube data hclean howner hnonescape hne
      (kappa + 1) t N) := by
  have hsubset := actualSelectedTail_sublevel_subset_incidenceTube
    data hclean howner hnonescape hne (kappa + 1) t
    (fun n z hz hres =>
      canonical_sublevel_subset_boundaryOwnerThickening
        data hclean howner hnonescape hne projection hsource hzero
        hkappa hdist n ht ⟨hz, hres⟩) N
  exact measureReal_mono hsubset

/-- The retraction certificate discharges matching-scale localization in
the existing Gaussian-tail consumer. Only the genuinely quantitative
one-time physical incidence charge remains as a separate premise. -/
theorem exists_eventual_actualSelected_likelihood_tail_of_retraction_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (hdist : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      dist z (projection z) ≤ kappa * ‖data.residual z‖)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hcharge : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (selectedIncidenceTube data hclean howner hnonescape hne
        (kappa + 1) t N) ≤ C N * t ^ q)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
          VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood
            data epsilon z ∂mu) / epsilon ^ q < eta := by
  apply exists_eventual_actualSelected_likelihood_tail_of_incidenceCharge
    data hclean howner hnonescape hne mu hdelta q C hC
    (fun n t ht _ z hz hres =>
      canonical_sublevel_subset_boundaryOwnerThickening
        data hclean howner hnonescape hne projection hsource hzero
        hkappa hdist n ht ⟨hz, hres⟩)
    hcharge heta

end
end VPSP.N2GenericCanonicalRetractionOwnerCharge20260927

#print axioms VPSP.N2GenericCanonicalRetractionOwnerCharge20260927.canonical_projection_mem_boundaryOwnerZeroTrace
#print axioms VPSP.N2GenericCanonicalRetractionOwnerCharge20260927.canonical_sublevel_subset_boundaryOwnerThickening
#print axioms VPSP.N2GenericCanonicalRetractionOwnerCharge20260927.canonical_selectedTail_sublevel_measure_le_incidenceTube
#print axioms VPSP.N2GenericCanonicalRetractionOwnerCharge20260927.exists_eventual_actualSelected_likelihood_tail_of_retraction_charge
