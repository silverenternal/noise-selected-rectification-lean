import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression
import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail
import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly
import Research.NoiseSelectedRectification.P1ActualEnergyAtlasReassembly

/-!
# Integrated Gaussian tail for the promoted NSR-S allocation

The geometric near-level allocation has a pointwise residual barrier.  This
module turns that already-derived barrier into a genuine integral estimate
under any probability prior.  It deliberately does not supply the NSR-S
evidence lower bound or a Hausdorff/coarea mass: those remain the N1/N2
normal-coordinate obligations.  Its purpose is narrower and exact: once a
posterior numerator is restricted to the promoted allocation's complement,
the complement has one literal exponentially small bound rather than an
unintegrated pointwise slogan.
-/

namespace VPSP.P2NSRSPromotedComplementTail

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1ActualEnergyAtlasReassembly

noncomputable section

/-- The actual nonnegative residual energy.  It is derived from the literal
NSR-S residual and is not a posterior-side field. -/
def residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : NSRSAmbient d → ℝ :=
  fun x => ‖data.residual x‖ ^ 2

theorem continuous_residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    Continuous (residualEnergy data) := by
  unfold residualEnergy NSRSFibreSkeleton.residual
  exact ((hclean.1.continuous.sub continuous_const).norm).pow 2

theorem measurable_residualEnergy
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) :
    Measurable (residualEnergy data) :=
  (continuous_residualEnergy data hclean).measurable

theorem residualEnergy_nonneg
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    0 ≤ residualEnergy data x := by
  unfold residualEnergy
  positivity

/-- The NSR-S likelihood is definitionally the generic Gaussian energy-gap
likelihood for its literal residual energy. -/
theorem residualGaussianLikelihood_eq_energyGapLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (epsilon : ℝ) :
    residualGaussianLikelihood data epsilon = energyGapLikelihood (residualEnergy data) epsilon := by
  rfl

/-- Exact finite-noise evidence reassembly on the one promoted physical
allocation.  The equality uses the actual residual likelihood under the
given probability prior: the countable cell sum and the complement integral
share exactly the same source family, so no numerator-only or
denominator-only allocation can be introduced later.  This is a literal
measure-theoretic identity; local normal limits and the `G_q` cell bound are
separate N1/N2 obligations. -/
theorem residualEvidence_eq_tsum_promotedAllocatedCells_add_complement
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    energyGapEvidence mu (residualEnergy data) epsilon =
      (∑' n, ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) +
      ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        residualGaussianLikelihood data epsilon x ∂mu := by
  have hforward : Measurable data.forward := hclean.1.continuous.measurable
  have hsource : ∀ n, MeasurableSet
      (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource data hclean howner hnonescape
      (nearLevelCanonicalAllocationCenters data hclean howner hnonescape hne n)).measurableSet
  have hregion : nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne =
      ⋃ n, nearLevelCanonicalAllocationSource data hclean howner hnonescape hne n := by
    unfold nearLevelCanonicalAllocatedRegion nearLevelCanonicalAllocatedCell
    exact P2NSRSCountableOwnershipCover.iUnion_disjointifyCover_eq _
  have hcell :
      (fun n => P1ActualEnergyAtlasReassembly.allocatedAtlasCell
        (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne) n) =
      fun n => nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n := by
    funext n
    ext z
    simp only [P1ActualEnergyAtlasReassembly.allocatedAtlasCell,
      nearLevelCanonicalAllocatedCell, P2NSRSCountableOwnershipCover.disjointifyCover]
    simp
  rw [hregion]
  have hraw := energyGapEvidence_eq_tsum_allocated_add_atlasOutside
    mu data.forward data.target
    (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne)
    hforward hsource hepsilon
  have hcell_point : ∀ n,
      P1ActualEnergyAtlasReassembly.allocatedAtlasCell
        (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne) n =
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n :=
    fun n => congrFun hcell n
  have henergy : P1ActualEnergyAtlasReassembly.residualEnergy data.forward data.target =
      residualEnergy data := by
    funext z
    rfl
  rw [henergy] at hraw
  simp_rw [hcell_point] at hraw
  simpa only [residualEnergy, residualGaussianLikelihood,
    NSRSFibreSkeleton.residual, P1ActualEnergyAtlasReassembly.residualEnergy,
    energyGapLikelihood, P1ActualEnergyAtlasReassembly.atlasOutside,
    P1ActualEnergyAtlasReassembly.atlasUnion] using hraw

/-- The same promoted allocation reassembles every bounded measurable
observable numerator, not only scalar evidence.  This is an exact identity
for the genuine residual Gaussian likelihood under the actual prior.  The
boundedness hypothesis is used only to establish integrability of the true
observable product; it does not supply a chart envelope or alter the cells. -/
theorem integral_test_mul_residualGaussianLikelihood_eq_tsum_promotedAllocatedCells_add_complement
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (htest : Measurable test)
    (bound : ℝ) (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x, test x * residualGaussianLikelihood data epsilon x ∂mu) =
      (∑' n, ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        test x * residualGaussianLikelihood data epsilon x ∂mu) +
      ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data epsilon x ∂mu := by
  let f : NSRSAmbient d → ℝ := fun x => test x * residualGaussianLikelihood data epsilon x
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hf : Integrable f mu := by
    exact hlike_integrable.bdd_mul htest.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hsplit : (∫ x, f x ∂mu) =
      (∫ x in nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne, f x ∂mu) +
        ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ, f x ∂mu :=
    (integral_add_compl
      (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne) hf).symm
  have hiUnion : (∫ x in nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne,
      f x ∂mu) =
      ∑' n, ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        f x ∂mu := by
    change (∫ x in ⋃ n, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      f x ∂mu) = _
    exact integral_iUnion
      (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
      (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
      hf.integrableOn
  change (∫ x, f x ∂mu) = _
  rw [hsplit, hiUnion]

/-- A positive rescaled limit on one literal promoted cell forces a genuine
full-evidence floor.  This is the correct N3 interface from local normal
analysis: the cell is part of the fixed shared allocation, its contribution
is a real set integral, and the lower bound is transferred to the full
evidence only by nonnegativity of the actual likelihood.  No separately
postulated evidence floor, selected-core posterior, or extra tail mass is
accepted. -/
theorem eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) (L : ℝ) (hL : 0 < L)
    (hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (L / 2) * epsilon ^ q ≤ energyGapEvidence mu (residualEnergy data) epsilon := by
  have hnear := (Metric.tendsto_nhds.mp hlimit) (L / 2) (by linarith : 0 < L / 2)
  filter_upwards [hnear, self_mem_nhdsWithin] with epsilon hdistance hepsilon
  have hepsilon_pow : 0 < epsilon ^ q := pow_pos hepsilon _
  have hscaled : L / 2 ≤
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q := by
    rw [Real.dist_eq] at hdistance
    have hlower := (abs_sub_lt_iff.mp hdistance).2
    linarith
  have hcell : (L / 2) * epsilon ^ q ≤
      ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu := by
    calc
      (L / 2) * epsilon ^ q ≤
          ((∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
            residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q) * epsilon ^ q :=
        mul_le_mul_of_nonneg_right hscaled hepsilon_pow.le
      _ = ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon x ∂mu := by
            field_simp [ne_of_gt hepsilon_pow]
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hcell_full :
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) ≤
      ∫ x, residualGaussianLikelihood data epsilon x ∂mu :=
    setIntegral_le_integral hlike_integrable
      (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)
  calc
    (L / 2) * epsilon ^ q ≤
        ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          residualGaussianLikelihood data epsilon x ∂mu := hcell
    _ ≤ ∫ x, residualGaussianLikelihood data epsilon x ∂mu := hcell_full
    _ = energyGapEvidence mu (residualEnergy data) epsilon := by
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      rfl

/-- The promoted allocation gives a true unnormalised posterior-tail bound
under every probability prior.  The integration region is exactly the
complement of the Borel near-level allocation; no second radius, envelope, or
tail measure appears. -/
theorem setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
      residualGaussianLikelihood data epsilon x ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  have htail := setIntegral_energyGapLikelihood_le_gapExponential
    (delta := Classical.choose hnonescape ^ 2) mu
    (measurable_residualEnergy data hclean)
    (residualEnergy_nonneg data) hepsilon
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (fun x hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)
  simpa only [neg_div] using htail

/-- The same promoted complement controls every bounded scalar posterior
numerator.  This is the required scalar-to-bounded-Lipschitz transfer at the
allocation level: no observable-specific physical region is chosen.  The
evidence lower bound needed after normalization remains a separate N3 node. -/
theorem norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
      test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
      bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) := by
  have hlike_nonneg : ∀ x, 0 ≤ residualGaussianLikelihood data epsilon x :=
    fun x => Real.exp_nonneg _
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hscalar := setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
    data hclean howner hnonescape hne mu hepsilon
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  calc
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
        bound * ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          residualGaussianLikelihood data epsilon x ∂mu :=
      VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement mu
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ test
        (residualGaussianLikelihood data epsilon) bound hbound hlike_nonneg hlike_integrable.integrableOn
    _ ≤ bound * Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) :=
      mul_le_mul_of_nonneg_left hscalar hbound_nonneg

/-- Once the still-open local normal analysis supplies its explicit evidence
floor, the promoted complement has vanishing **normalized** posterior mass.
The posterior is the genuine finite-noise Gaussian energy posterior under the
given probability prior, not a selected-atlas proxy. -/
theorem promotedComplement_posteriorWeight_tendsto_zero_of_evidence_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (evidenceFloor : ℝ) (hevidenceFloor : 0 < evidenceFloor) (q : ℕ)
    (hevidence : ∀ epsilon : ℝ, 0 < epsilon →
      evidenceFloor * epsilon ^ q ≤ energyGapEvidence mu (residualEnergy data) epsilon) :
    Tendsto
      (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply energyGapPosteriorRegionWeight_tendsto_zero mu
    (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    (delta := Classical.choose hnonescape ^ 2)
    (sq_pos_of_pos (Classical.choose_spec hnonescape).1)
    hevidenceFloor q
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (fun x hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)
    hevidence

/- A local rescaled cell limit supplies exactly the eventual evidence floor
needed by the posterior tail theorem.  This adapter keeps the limit
hypothesis local and does not promote it to a global-in-noise estimate. -/
theorem promotedComplement_posteriorWeight_tendsto_zero_of_rescaled_limit
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) (L : ℝ) (hL : 0 < L)
    (hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto
      (fun epsilon : ℝ => energyGapPosteriorRegionWeight mu (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    mu (measurable_residualEnergy data hclean) (residualEnergy_nonneg data)
    (delta := Classical.choose hnonescape ^ 2)
    (sq_pos_of_pos (Classical.choose_spec hnonescape).1)
    (evidenceFloor := L / 2) (by linarith) q
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ
    (measurableSet_nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne).compl
    (fun x hx => residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hx)
    (eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit
      data hclean howner hnonescape hne mu n q L hL hlimit)

/-- The normalized complement contribution of every bounded scalar test
vanishes under the same evidence floor.  This is precisely the tail transfer
needed by bounded-Lipschitz convergence; it keeps the physical region and the
normalizer identical to the scalar evidence path. -/
theorem normalized_test_promotedComplement_tendsto_zero_of_evidence_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (evidenceFloor : ℝ) (hevidenceFloor : 0 < evidenceFloor) (q : ℕ)
    (hevidence : ∀ epsilon : ℝ, 0 < epsilon →
      evidenceFloor * epsilon ^ q ≤ energyGapEvidence mu (residualEnergy data) epsilon) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          test x * residualGaussianLikelihood data epsilon x ∂mu) /
          energyGapEvidence mu (residualEnergy data) epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  have hweight := promotedComplement_posteriorWeight_tendsto_zero_of_evidence_floor
    data hclean howner hnonescape hne mu evidenceFloor hevidenceFloor q hevidence
  have hupper : Tendsto
      (fun epsilon : ℝ =>
        bound * energyGapPosteriorRegionWeight mu (residualEnergy data) epsilon
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hweight
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hevidence_pos : 0 < energyGapEvidence mu (residualEnergy data) epsilon := by
    exact lt_of_lt_of_le (mul_pos hevidenceFloor (pow_pos hepsilon _)) (hevidence epsilon hepsilon)
  have hlike_nonneg : ∀ x, 0 ≤ residualGaussianLikelihood data epsilon x :=
    fun x => Real.exp_nonneg _
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hnum := VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement mu
    (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ test
    (residualGaussianLikelihood data epsilon) bound hbound hlike_nonneg hlike_integrable.integrableOn
  rw [norm_div, Real.norm_of_nonneg hevidence_pos.le]
  calc
    ‖∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ /
        energyGapEvidence mu (residualEnergy data) epsilon ≤
        (bound * ∫ x in (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ,
          residualGaussianLikelihood data epsilon x ∂mu) /
          energyGapEvidence mu (residualEnergy data) epsilon :=
      div_le_div_of_nonneg_right hnum hevidence_pos.le
    _ = bound * energyGapPosteriorRegionWeight mu (residualEnergy data) epsilon
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ := by
      unfold energyGapPosteriorRegionWeight
      rw [← residualGaussianLikelihood_eq_energyGapLikelihood]
      ring



/-- A reusable off-fibre remainder envelope.  Any measurable remainder contained
in the promoted complement inherits the same Gaussian gap, with the sharper
factor given by its actual prior mass.  This is the caller-facing form for a
single physical cell remainder: the geometry only has to prove the subset
inclusion and the measure estimate. -/
theorem setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (remainder : Set (NSRSAmbient d))
    (hmeas : MeasurableSet remainder)
    (hsub : remainder ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) ≤
      Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
        (mu remainder).toReal := by
  let C : ℝ := Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2)))
  have hInt : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hmono :
      (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) ≤
        ∫ _x in remainder, C ∂mu := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hmeas
    intro x hx
    dsimp [C]
    exact residualGaussianLikelihood_le_outside_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hepsilon (hsub hx)
  calc
    (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) ≤
        ∫ _x in remainder, C ∂mu := hmono
    _ = C * (mu remainder).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ = Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
        (mu remainder).toReal := by rfl

/-- The same off-fibre envelope after multiplication by a bounded observable.
The absolute numerator is controlled by the remainder mass and the Gaussian
gap, so a physical caller can supply its own off-fibre measure estimate. -/
theorem norm_setIntegral_test_mul_residualGaussianLikelihood_le_remainder_gap_mul_measure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (remainder : Set (NSRSAmbient d))
    (hmeas : MeasurableSet remainder)
    (hsub : remainder ⊆
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ)
    (test : NSRSAmbient d → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ‖∫ x in remainder,
        test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
      bound * (Real.exp (-(Classical.choose hnonescape ^ 2 / (2 * epsilon ^ 2))) *
        (mu remainder).toReal) := by
  have hbound_nonneg : 0 ≤ bound := by
    rcases hne with ⟨x, _⟩
    exact (norm_nonneg _).trans (hbound x)
  have hlike_nonneg : ∀ x, 0 ≤ residualGaussianLikelihood data epsilon x :=
    fun x => Real.exp_nonneg _
  have hlike_integrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hepsilon
  have hnum := VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement
    mu remainder test (residualGaussianLikelihood data epsilon) bound hbound
    hlike_nonneg hlike_integrable.integrableOn
  have hscalar := setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure
    data hclean howner hnonescape hne mu remainder hmeas hsub hepsilon
  calc
    ‖∫ x in remainder, test x * residualGaussianLikelihood data epsilon x ∂mu‖ ≤
        bound * (∫ x in remainder, residualGaussianLikelihood data epsilon x ∂mu) := hnum
    _ ≤ bound * (Real.exp (-(Classical.choose hnonescape ^ 2 /
          (2 * epsilon ^ 2))) * (mu remainder).toReal) :=
      mul_le_mul_of_nonneg_left hscalar hbound_nonneg

end

end VPSP.P2NSRSPromotedComplementTail

#print axioms VPSP.P2NSRSPromotedComplementTail.continuous_residualEnergy
#print axioms VPSP.P2NSRSPromotedComplementTail.residualEvidence_eq_tsum_promotedAllocatedCells_add_complement
#print axioms VPSP.P2NSRSPromotedComplementTail.integral_test_mul_residualGaussianLikelihood_eq_tsum_promotedAllocatedCells_add_complement
#print axioms VPSP.P2NSRSPromotedComplementTail.eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit
#print axioms VPSP.P2NSRSPromotedComplementTail.setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
#print axioms VPSP.P2NSRSPromotedComplementTail.norm_setIntegral_test_mul_residualGaussianLikelihood_le_promoted_gap
#print axioms VPSP.P2NSRSPromotedComplementTail.promotedComplement_posteriorWeight_tendsto_zero_of_evidence_floor
#print axioms VPSP.P2NSRSPromotedComplementTail.normalized_test_promotedComplement_tendsto_zero_of_evidence_floor
#print axioms VPSP.P2NSRSPromotedComplementTail.setIntegral_residualGaussianLikelihood_le_remainder_gap_mul_measure
#print axioms VPSP.P2NSRSPromotedComplementTail.norm_setIntegral_test_mul_residualGaussianLikelihood_le_remainder_gap_mul_measure
