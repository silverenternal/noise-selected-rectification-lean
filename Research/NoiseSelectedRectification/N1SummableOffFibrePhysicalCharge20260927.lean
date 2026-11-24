import Research.NoiseSelectedRectification.N2ActualSelectedTailPriorMass20260926
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
Once an F-side normal/tangent estimate supplies a summable coefficient on
each *actual* selected physical cell, this module reassembles those very cells
into a uniform finite-noise likelihood tail.  The local coarea estimate is an
explicit premise; no zero-section identity is silently used off fibre.
-/

namespace VPSP.N1SummableOffFibrePhysicalCharge20260927

open Set MeasureTheory Filter Topology
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail

noncomputable section

/-- A common tangent reference measure automatically supplies a summable
coefficient when its measurable tangent bases are disjoint. This is one
concrete producer for the abstract summability premise below. -/
theorem summable_restricted_tangent_charges
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (G : T → ℝ) (hG : Integrable G ν) :
    Summable (fun n => ∫ t in B n, G t ∂ν) := by
  exact (hasSum_integral_iUnion hB hdisj hG.integrableOn).summable

/-- The same reference continues to work under a common nonnegative
distortion multiplier, such as a uniform Haar/Jacobian envelope. -/
theorem summable_restricted_tangent_charges_mul
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (G : T → ℝ) (hG : Integrable G ν) (D : ℝ) :
    Summable (fun n => D * ∫ t in B n, G t ∂ν) := by
  simpa only [mul_comm] using
    (summable_restricted_tangent_charges ν B hB hdisj G hG).mul_right D

/-- A summable same-cell physical charge produces a uniform normalized
likelihood tail. This is an assembly theorem; its local estimate is where
the nonlinear physical coarea work must enter. -/
theorem exists_uniform_tail_of_summable_cell_charge
    {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (cell : ℕ → Set Ω)
    (hcell : ∀ n, MeasurableSet (cell n))
    (hdisj : Pairwise (Function.onFun Disjoint cell))
    (K : ℕ → ℝ) (hK : Summable K)
    (f : ℝ → Ω → ℝ)
    (hf : ∀ ε, 0 < ε → Integrable (f ε) mu)
    (q : ℕ)
    (hlocal : ∀ n ε, 0 < ε →
      (∫ x in cell n, f ε x ∂mu) ≤ K n * ε ^ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ x in allocatedTail cell N, f ε x ∂mu) / ε ^ q < η := by
  have htend : Tendsto (fun N => ∑' k, K (k + N)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_sum_nat_add K
  obtain ⟨N, hN'⟩ := Filter.eventually_atTop.1
    (htend.eventually (eventually_lt_nhds hη))
  have hN : (∑' k, K (k + N)) < η := hN' N le_rfl
  refine ⟨N, ?_⟩
  intro ε hε
  have hpow : 0 < ε ^ q := pow_pos hε _
  have htail : allocatedTail cell N = ⋃ k, cell (k + N) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, hmem⟩ := mem_iUnion₂.mp hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact mem_iUnion.mpr ⟨k, by simpa only [Nat.add_comm] using hmem⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨k + N, Nat.le_add_left _ _, hk⟩
  have hint : IntegrableOn (f ε) (⋃ k, cell (k + N)) mu :=
    (hf ε hε).integrableOn
  have hpair : Pairwise (Function.onFun Disjoint fun k => cell (k + N)) := by
    intro i j hij
    exact hdisj (by omega : i + N ≠ j + N)
  have hhas := hasSum_integral_iUnion (fun k => hcell (k + N)) hpair hint
  have heq := hhas.tsum_eq.symm
  have hsum : (∑' k, ∫ x in cell (k + N), f ε x ∂mu) ≤
      ∑' k, K (k + N) * ε ^ q := by
    apply Summable.tsum_le_tsum
    · intro k
      exact hlocal (k + N) ε hε
    · exact hhas.summable
    · simpa only [Function.comp_def] using
        (hK.comp_injective (fun _ _ h => Nat.add_right_cancel h)).mul_right (ε ^ q)
  have hbound : (∫ x in ⋃ k, cell (k + N), f ε x ∂mu) ≤
      (∑' k, K (k + N)) * ε ^ q := by
    rw [heq]
    simpa only [tsum_mul_right] using hsum
  have hdiv := (div_le_iff₀ hpow).2 hbound
  rw [htail]
  exact lt_of_le_of_lt hdiv hN

/-- Literal NSR-S caller on the promoted selected allocation. The only
additional geometric input is a summable coefficient for the actual
finite-noise integral of each whole physical cell. -/
theorem exists_uniform_actualSelected_tail_of_summable_physical_charge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) (K : ℕ → ℝ) (hK : Summable K)
    (hlocal : ∀ n ε, 0 < ε →
      (∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂mu) ≤ K n * ε ^ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ z in allocatedTail
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
        residualGaussianLikelihood data ε z ∂mu) / ε ^ q < η := by
  apply exists_uniform_tail_of_summable_cell_charge mu
    (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
    K hK (residualGaussianLikelihood data) ?_ q hlocal hη
  intro ε hε
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
    (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hε

/-- A shared tangent frame with disjoint measurable bases turns the local
off-fibre Gaussian envelope into a summable charge automatically. The
physical cell estimate, shared frame and disjoint tangent projection are
all explicit premises: the canonical selected allocation alone does not
currently produce them. -/
theorem exists_uniform_actualSelected_tail_of_common_tangent_envelope
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ)
    {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (B : ℕ → Set T) (hB : ∀ n, MeasurableSet (B n))
    (hBdisj : Pairwise (Function.onFun Disjoint B))
    (G : T → ℝ) (hG : Integrable G ν)
    (D : ℝ)
    (hlocal : ∀ n ε, 0 < ε →
      (∫ z in nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂mu) ≤
          (D * ∫ t in B n, G t ∂ν) * ε ^ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ ε : ℝ, 0 < ε →
      (∫ z in allocatedTail
        (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
        residualGaussianLikelihood data ε z ∂mu) / ε ^ q < η := by
  exact exists_uniform_actualSelected_tail_of_summable_physical_charge
    data hclean howner hnonescape hne mu q
    (fun n => D * ∫ t in B n, G t ∂ν)
    (summable_restricted_tangent_charges_mul ν B hB hBdisj G hG D)
    hlocal hη

end
end VPSP.N1SummableOffFibrePhysicalCharge20260927

#print axioms VPSP.N1SummableOffFibrePhysicalCharge20260927.exists_uniform_tail_of_summable_cell_charge
#print axioms VPSP.N1SummableOffFibrePhysicalCharge20260927.exists_uniform_actualSelected_tail_of_summable_physical_charge
#print axioms VPSP.N1SummableOffFibrePhysicalCharge20260927.summable_restricted_tangent_charges
#print axioms VPSP.N1SummableOffFibrePhysicalCharge20260927.summable_restricted_tangent_charges_mul
#print axioms VPSP.N1SummableOffFibrePhysicalCharge20260927.exists_uniform_actualSelected_tail_of_common_tangent_envelope
