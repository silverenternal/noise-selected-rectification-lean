import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeSymmetryGate20260927

/-! A selection-contract countermodel for the proposed two-shift source
transport. This is an abstract family of open selected neighborhoods, not the
literal strict-IFT choice or the original least-grid canonical region. -/

namespace VPSP.N2PeriodicAbstractSourceTransportCountermodel20260927

open Set

def selectedSource (n : ℤ) : Set ℝ :=
  Metric.ball (2 * (n : ℝ)) (if n = 0 then 1 else 1 / 4)

def selectedRegion : Set ℝ := ⋃ n : ℤ, selectedSource n

theorem selectedSource_open (n : ℤ) : IsOpen (selectedSource n) := by
  exact Metric.isOpen_ball

theorem selectedSource_contains_centre (n : ℤ) :
    2 * (n : ℝ) ∈ selectedSource n := by
  apply Metric.mem_ball_self
  by_cases hn : n = 0 <;> simp [hn]

theorem half_mem_selectedRegion : (1 / 2 : ℝ) ∈ selectedRegion := by
  apply Set.mem_iUnion.mpr
  refine ⟨0, ?_⟩
  norm_num [selectedSource, Metric.mem_ball, Real.dist_eq]

theorem nine_halves_not_mem_selectedRegion : (9 / 2 : ℝ) ∉ selectedRegion := by
  intro h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
  have hd : |(9 / 2 : ℝ) - 2 * (n : ℝ)| <
      (if n = 0 then 1 else 1 / 4) := by
    simpa [selectedSource, Metric.mem_ball, Real.dist_eq] using hn
  by_cases h0 : n = 0
  · subst n
    norm_num at hd
  · simp only [h0, ↓reduceIte] at hd
    rcases le_total n 2 with hle | hge
    · have hleR : (n : ℝ) ≤ 2 := by exact_mod_cast hle
      have hnonneg : 0 ≤ (9 / 2 : ℝ) - 2 * (n : ℝ) := by linarith
      rw [abs_of_nonneg hnonneg] at hd
      linarith
    · by_cases h2 : n = 2
      · subst n
        norm_num at hd
      · have h3 : 3 ≤ n := by omega
        have h3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
        have hnonpos : (9 / 2 : ℝ) - 2 * (n : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos] at hd
        linarith

/-- Pointwise open neighborhoods around every two-periodic centre do not
force backward two-shift transport of their union. -/
theorem selectedRegion_back_transport_fails :
    ¬ ∀ (k : ℤ) (x : ℝ), x + 2 * (k : ℝ) ∈ selectedRegion →
      x ∈ selectedRegion := by
  intro h
  apply nine_halves_not_mem_selectedRegion
  have hshift := h (-2) (9 / 2 : ℝ)
  apply hshift
  convert half_mem_selectedRegion using 1
  norm_num

end VPSP.N2PeriodicAbstractSourceTransportCountermodel20260927

#print axioms VPSP.N2PeriodicAbstractSourceTransportCountermodel20260927.selectedRegion_back_transport_fails
