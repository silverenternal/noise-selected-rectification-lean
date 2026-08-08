import Mathlib.Probability.CDF

/-!
# Exact one-dimensional stationarity boundary

This file proves the measure-theoretic uniqueness step used by the
one-dimensional OU-rectification argument: two strictly increasing transports
of the same probability measure coincide when the common target CDF is
strictly increasing.

For rectification, the remaining external obligation is to prove that the
well-posed scalar ODE endpoint map is strictly increasing.  Marginal
preservation then supplies equality of pushforwards, and the theorem below
identifies the endpoint with the monotone/Brenier transport.
-/

namespace VPSP.BrenierStationarity

open MeasureTheory ProbabilityTheory Set

/-- A continuous injective homotopy of scalar maps starting at the identity
cannot reverse orientation.  This is the exact topological step needed after
an ODE flow has supplied continuity and injectivity of every time slice. -/
theorem continuous_injective_homotopy_strictMono_endpoint
    (F : ℝ → ℝ → ℝ)
    (hspace : ∀ t, Continuous (F t))
    (htime : ∀ x, Continuous (fun t => F t x))
    (hinjective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (F t))
    (hzero : F 0 = id) :
    StrictMono (F 1) := by
  rcases (hspace 1).strictMono_of_inj (hinjective 1 (right_mem_Icc.mpr zero_le_one)) with
    hmono | hanti
  · exact hmono
  · exfalso
    let gap : ℝ → ℝ := fun t => F t 1 - F t 0
    have hgapContinuous : Continuous gap := (htime 1).sub (htime 0)
    have hgapZero : gap 0 = 1 := by simp [gap, hzero]
    have hgapOne : gap 1 < 0 := by
      dsimp [gap]
      linarith [hanti zero_lt_one]
    have hbetween : (0 : ℝ) ∈ Icc (gap 1) (gap 0) := by
      rw [hgapZero]
      exact ⟨hgapOne.le, zero_le_one⟩
    obtain ⟨t, ht, hgap⟩ :=
      intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        hgapContinuous.continuousOn hbetween
    have heq : F t 1 = F t 0 := by
      dsimp [gap] at hgap
      linarith
    have := hinjective t ht heq
    norm_num at this

theorem cdf_map_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : StrictMono f) (x : ℝ) :
    cdf (μ.map f) (f x) = cdf μ x := by
  have hmeas : Measurable f := hf.monotone.measurable
  letI : IsProbabilityMeasure (μ.map f) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hmeas measurableSet_Iic]
  have hpreimage : f ⁻¹' Iic (f x) = Iic x := by
    ext y
    simp only [mem_preimage, mem_Iic]
    exact hf.le_iff_le
  rw [hpreimage]

/-- Uniqueness of a strictly increasing one-dimensional transport at the map
level, not merely almost everywhere, under a strictly increasing target CDF. -/
theorem strictMono_transport_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f g : ℝ → ℝ) (hf : StrictMono f) (hg : StrictMono g)
    (hmap : μ.map f = μ.map g)
    (htarget : StrictMono (cdf (μ.map f))) :
    f = g := by
  funext x
  apply htarget.injective
  calc
    cdf (μ.map f) (f x) = cdf μ x := cdf_map_strictMono μ f hf x
    _ = cdf (μ.map g) (g x) := (cdf_map_strictMono μ g hg x).symm
    _ = cdf (μ.map f) (g x) := by rw [hmap]

/-- Rectification-facing form: any strictly increasing endpoint with the same
pushforward as a strictly increasing Brenier candidate equals that candidate. -/
theorem ordered_endpoint_eq_brenier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (endpoint brenier : ℝ → ℝ)
    (hendpoint : StrictMono endpoint) (hbrenier : StrictMono brenier)
    (hsameTarget : μ.map endpoint = μ.map brenier)
    (htarget : StrictMono (cdf (μ.map brenier))) :
    endpoint = brenier := by
  apply strictMono_transport_unique μ endpoint brenier hendpoint hbrenier hsameTarget
  simpa only [hsameTarget] using htarget

/-- One-dimensional stationarity packaged at the flow boundary: a continuous
injective endpoint homotopy and marginal preservation force the terminal map
to be the monotone/Brenier transport. -/
theorem homotopy_endpoint_eq_brenier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ → ℝ) (brenier : ℝ → ℝ)
    (hspace : ∀ t, Continuous (F t))
    (htime : ∀ x, Continuous (fun t => F t x))
    (hinjective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (F t))
    (hzero : F 0 = id)
    (hbrenier : StrictMono brenier)
    (hsameTarget : μ.map (F 1) = μ.map brenier)
    (htarget : StrictMono (cdf (μ.map brenier))) :
    F 1 = brenier := by
  exact ordered_endpoint_eq_brenier μ (F 1) brenier
    (continuous_injective_homotopy_strictMono_endpoint F hspace htime hinjective hzero)
    hbrenier hsameTarget htarget

/-- A positive scalar Gaussian endpoint is determined by its variance. -/
theorem positive_scale_eq_of_sq_eq (endpointScale targetScale : ℝ)
    (hendpoint : 0 < endpointScale) (htarget : 0 < targetScale)
    (hvariance : endpointScale ^ 2 = targetScale ^ 2) :
    endpointScale = targetScale := by
  nlinarith

/-- Coordinatewise form used after simultaneous diagonalization of a
commuting Gaussian rectification flow. -/
theorem commutingGaussian_scales_unique {ι : Type*}
    (endpointScale targetScale : ι → ℝ)
    (hendpoint : ∀ i, 0 < endpointScale i)
    (htarget : ∀ i, 0 < targetScale i)
    (hvariance : ∀ i, endpointScale i ^ 2 = targetScale i ^ 2) :
    endpointScale = targetScale := by
  funext i
  exact positive_scale_eq_of_sq_eq _ _ (hendpoint i) (htarget i) (hvariance i)

end VPSP.BrenierStationarity

#print axioms VPSP.BrenierStationarity.cdf_map_strictMono
#print axioms VPSP.BrenierStationarity.strictMono_transport_unique
#print axioms VPSP.BrenierStationarity.ordered_endpoint_eq_brenier
#print axioms VPSP.BrenierStationarity.continuous_injective_homotopy_strictMono_endpoint
#print axioms VPSP.BrenierStationarity.homotopy_endpoint_eq_brenier
#print axioms VPSP.BrenierStationarity.commutingGaussian_scales_unique
