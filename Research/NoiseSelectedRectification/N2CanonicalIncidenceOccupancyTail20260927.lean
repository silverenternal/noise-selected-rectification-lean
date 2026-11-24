import Research.NoiseSelectedRectification.N2CanonicalSelectedBoundaryOwner20260927
import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! A conditional common physical tail bound on the original selected
allocation. The matching-scale incidence localization and its one-time
measure charge remain explicit premises, not F-side theorems here. -/

namespace VPSP.N2CanonicalIncidenceOccupancyTail20260927

open Set MeasureTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.N2CanonicalSelectedBoundaryOwner20260927

noncomputable section

/-- The *single physical union* of selected-tail cells near their exact
own/earlier-owner/frontier zero incidence sets at scale `κ*t`. -/
def selectedIncidenceTube
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (κ t : ℝ) (N : ℕ) : Set (NSRSAmbient d) :=
  ⋃ n ∈ {n : ℕ | N ≤ n},
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      Metric.thickening (κ * t)
        (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n)

/-- Matching-scale localization on each original selected cell sends the
same physical tail's sublevel set into the one-time incidence union. -/
theorem actualSelectedTail_sublevel_subset_incidenceTube
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (κ t : ℝ)
    (hloc : ∀ n z, z ∈ nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n → ‖data.residual z‖ ≤ t →
        z ∈ Metric.thickening (κ * t)
          (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n))
    (N : ℕ) :
    allocatedTail
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N ∩
      {z | ‖data.residual z‖ ≤ t} ⊆
        selectedIncidenceTube data hclean howner hnonescape hne κ t N := by
  intro z hz
  obtain ⟨n, hn, hcell⟩ := mem_iUnion₂.mp hz.1
  change z ∈ ⋃ n ∈ {n : ℕ | N ≤ n},
    nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∩
      Metric.thickening (κ * t)
        (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n)
  exact mem_iUnion₂.mpr ⟨n, hn, ⟨hcell, hloc n z hcell hz.2⟩⟩

/-- A one-time charge of the explicit actual incidence tubes yields the
uniform initial-index selected physical Gaussian tail. The two new
quantitative premises are displayed separately: matching-scale localization
and owner-incidence tube mass. -/
theorem exists_eventual_actualSelected_likelihood_tail_of_incidenceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {delta κ : ℝ} (hdelta : 0 < delta) (q : ℕ)
    (C : ℕ → ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hloc : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      ∀ z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        ‖data.residual z‖ ≤ t →
          z ∈ Metric.thickening (κ * t)
            (selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n))
    (hcharge : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (selectedIncidenceTube data hclean howner hnonescape hne κ t N) ≤
        C N * t ^ q)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q < eta := by
  let rho : NSRSAmbient d → ℝ := fun z => ‖data.residual z‖
  have hrho : Measurable rho := by
    unfold rho NSRSFibreSkeleton.residual
    exact ((hclean.1.continuous.sub continuous_const).norm).measurable
  have hnonneg : ∀ z, 0 ≤ rho z := fun _ => norm_nonneg _
  have hcell : ∀ n, MeasurableSet
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) :=
    measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
  have htail : ∀ N, MeasurableSet (allocatedTail
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N) :=
    measurableSet_allocatedTail _ hcell
  have hvolume : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ delta / 2 →
      mu.real (allocatedTail
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N ∩
        {z | rho z ≤ t}) ≤ C N * t ^ q := by
    intro N t ht htdelta
    have hsubset := actualSelectedTail_sublevel_subset_incidenceTube
      data hclean howner hnonescape hne κ t (fun n z hz hres =>
        hloc n t ht htdelta z hz hres) N
    exact (measureReal_mono hsubset).trans (hcharge N t ht htdelta)
  have hresult := exists_eventual_uniform_restricted_gaussian_tail
    mu rho hrho hnonneg
    (allocatedTail (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne))
    htail hdelta q C hC hvolume heta
  simpa only [rho, VPSP.P2SublevelEvidencePowerLaw.gaussianLikelihood,
    residualGaussianLikelihood] using hresult

end
end VPSP.N2CanonicalIncidenceOccupancyTail20260927

#print axioms VPSP.N2CanonicalIncidenceOccupancyTail20260927.actualSelectedTail_sublevel_subset_incidenceTube
#print axioms VPSP.N2CanonicalIncidenceOccupancyTail20260927.exists_eventual_actualSelected_likelihood_tail_of_incidenceCharge
