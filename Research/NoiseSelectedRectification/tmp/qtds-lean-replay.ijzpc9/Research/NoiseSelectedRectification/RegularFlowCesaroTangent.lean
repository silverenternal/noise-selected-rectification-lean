import Research.NoiseSelectedRectification.RegularFlowTangentDomain
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cesàro tangents of measure-preserving regular-flow germs

The analytic step from a regular-flow integral equation to its initial
velocity is a Banach-valued Cesàro theorem.  It does not assume the desired
secant limit: right strong continuity of the transported velocity gives the
derivative of its Bochner primitive, and the integral equation identifies
that primitive with the flow displacement.

The final theorem specializes this argument to the `L²` Koopman orbit of a
measure-preserving flow.  Measure preservation is used to define every
composition in the `L²` quotient; the earlier representative-independence
theorem ensures that this construction does not depend on pointwise choices
of an almost-everywhere flow representative.

## Dependency boundary

The raw-to-`L²` upgrade below has four independent steps.

1. A common conull set of continuous state trajectories gives sequential
   pointwise convergence after every convergent time sequence.
2. Measure preservation supplies uniform integrability and makes each Koopman
   time slice an isometry.
3. The finite weakly regular normal Borel hypotheses make bounded continuous
   observables dense in finite `Lᵖ`; the common isometry bound extends strong
   continuity from this core to every `Lᵖ` observable.
4. Continuity of the resulting Banach-valued orbit implies its strong Bochner
   measurability, so measurability is not separate regular-flow data.

No semigroup or evolution-family law is used.  Such a law would only be needed
to propagate information known solely at time zero to arbitrary base times;
the hypothesis here already gives continuous trajectories at every time.
-/

namespace VPSP.RegularFlowCesaroTangent

open Filter MeasureTheory Set Topology
open scoped ENNReal

section AeTrajectoryContinuity

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable [OpensMeasurableSpace X] [NormedAddCommGroup E]
variable {μ : Measure X} [IsFiniteMeasure μ] [SecondCountableTopologyEither X E]
variable {p : ℝ≥0∞}

/-- Sequential continuity on the continuous `Lᵖ` core when both the varying
and limiting transformations are merely measurable and measure preserving.
This is the two-map form of the identity-germ lemma in
`RegularFlowTangentDomain`. -/
theorem eLpNorm_comp_tendsto_of_ae_flow_tendsto
    (u : X → E) (hu_cont : Continuous u) (hu : MemLp u p μ)
    {flow : ℕ → X → X} {flowLimit : X → X}
    (hpres : ∀ n, MeasurePreserving (flow n) μ μ)
    (hpresLimit : MeasurePreserving flowLimit μ μ)
    (hflow : ∀ᵐ x ∂μ, Tendsto (fun n => flow n x) atTop (𝓝 (flowLimit x)))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun n => eLpNorm (u ∘ flow n - u ∘ flowLimit) p μ)
      atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (u ∘ flow n) μ := fun n =>
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving (hpres n).quasiMeasurePreserving
  have hlimit_mem : MemLp (u ∘ flowLimit) p μ := hu.comp_measurePreserving hpresLimit
  have hconst : UniformIntegrable (fun _ : ℕ => u) p μ :=
    uniformIntegrable_const hp hp_top hu
  have hp_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hui : UniformIntegrable (fun n => u ∘ flow n) p μ := by
    refine uniformIntegrable_of hp hp_top hmeas ?_
    intro ε hε
    obtain ⟨C, hC⟩ := hconst.spec hp_zero hp_top hε
    refine ⟨C, fun n => ?_⟩
    let tail : X → E := {x | C ≤ ‖u x‖₊}.indicator u
    have htail_meas : AEStronglyMeasurable tail μ := by
      dsimp [tail]
      exact hu_cont.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const hu_cont.nnnorm.measurable)
    have hpoint :
        {x | C ≤ ‖(u ∘ flow n) x‖₊}.indicator (u ∘ flow n) = tail ∘ flow n := by
      funext x
      by_cases hx : C ≤ ‖u (flow n x)‖₊ <;> simp [tail, hx]
    rw [hpoint, eLpNorm_comp_measurePreserving htail_meas (hpres n)]
    exact hC 0
  refine tendsto_Lp_finite_of_tendsto_ae hp hp_top hmeas hlimit_mem
    hui.unifIntegrable ?_
  filter_upwards [hflow] with x hx
  exact hu_cont.continuousAt.tendsto.comp hx

section GlobalKoopmanOrbit

variable [BorelSpace X] [NormedSpace ℝ E] [Fact (1 ≤ p)]

/-- A bounded continuous observable has a globally strongly continuous
Koopman orbit when almost every state trajectory is continuous and every time
slice preserves the reference measure. -/
theorem boundedContinuous_koopmanOrbit_continuous
    (u : BoundedContinuousFunction X E) (flow : ℝ → X → X)
    (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (htrajectory : ∀ᵐ x ∂μ, Continuous fun t => flow t x)
    (hp_top : p ≠ ∞) :
    Continuous fun t => Lp.compMeasurePreserving (flow t) (hpres t)
      (BoundedContinuousFunction.toLp p μ ℝ u) := by
  rw [continuous_iff_seqContinuous]
  intro times t htimes
  rw [tendsto_iff_edist_tendsto_0]
  have hflow_seq : ∀ᵐ x ∂μ,
      Tendsto (fun n => flow (times n) x) atTop (𝓝 (flow t x)) := by
    filter_upwards [htrajectory] with x hx
    exact (hx.tendsto t).comp htimes
  have hu_mem : MemLp (u : X → E) p μ :=
    (BoundedContinuousFunction.memLp_top u).mono_exponent le_top
  have hraw := eLpNorm_comp_tendsto_of_ae_flow_tendsto
    (u : X → E) u.continuous hu_mem
    (fun n => hpres (times n)) (hpres t) hflow_seq Fact.out hp_top
  apply hraw.congr'
  filter_upwards with n
  rw [Lp.edist_def]
  have hn :
      (Lp.compMeasurePreserving (flow (times n)) (hpres (times n))
          (BoundedContinuousFunction.toLp p μ ℝ u) : X → E) =ᵐ[μ]
        (u : X → E) ∘ flow (times n) :=
    (Lp.coeFn_compMeasurePreserving
      (BoundedContinuousFunction.toLp p μ ℝ u) (hpres (times n))).trans
      ((hpres (times n)).quasiMeasurePreserving.ae
        (BoundedContinuousFunction.coeFn_toLp p μ ℝ u))
  have ht :
      (Lp.compMeasurePreserving (flow t) (hpres t)
          (BoundedContinuousFunction.toLp p μ ℝ u) : X → E) =ᵐ[μ]
        (u : X → E) ∘ flow t :=
    (Lp.coeFn_compMeasurePreserving
      (BoundedContinuousFunction.toLp p μ ℝ u) (hpres t)).trans
      ((hpres t).quasiMeasurePreserving.ae
        (BoundedContinuousFunction.coeFn_toLp p μ ℝ u))
  exact eLpNorm_congr_ae (hn.symm.sub ht.symm)

/-- Almost-everywhere continuity of all state trajectories and
measure-preservation of every time slice induce a globally strongly
continuous Koopman orbit on every finite `Lᵖ` space.

No semigroup law is needed: continuity is first proved on bounded continuous
observables and then extended through their `Lᵖ` density using the common
isometry bound of all Koopman operators. -/
theorem koopmanOrbit_continuous
    [NormalSpace X] [μ.WeaklyRegular]
    (u : Lp E p μ) (flow : ℝ → X → X)
    (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (htrajectory : ∀ᵐ x ∂μ, Continuous fun t => flow t x)
    (hp_top : p ≠ ∞) :
    Continuous fun t => Lp.compMeasurePreserving (flow t) (hpres t) u := by
  have hdense : Dense (Set.range
      (BoundedContinuousFunction.toLp p μ ℝ :
        BoundedContinuousFunction X E → Lp E p μ)) :=
    BoundedContinuousFunction.toLp_denseRange E μ ℝ hp_top
  have hjoint : Continuous fun z : Lp E p μ × ℝ =>
      Lp.compMeasurePreserving (flow z.2) (hpres z.2) z.1 := by
    refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 hdense ?_ ?_
    · intro v hv
      rcases hv with ⟨g, rfl⟩
      exact boundedContinuous_koopmanOrbit_continuous
        g flow hpres htrajectory hp_top
    · intro t
      exact (Lp.isometry_compMeasurePreserving (hpres t)).lipschitz
  exact hjoint.comp (continuous_const.prodMk continuous_id)

/-- Strong Bochner measurability of a Koopman orbit is a consequence, rather
than an independent hypothesis, of the primitive trajectory assumptions in
`koopmanOrbit_continuous`. -/
theorem koopmanOrbit_stronglyMeasurableAtFilter
    [NormalSpace X] [μ.WeaklyRegular]
    (u : Lp E p μ) (flow : ℝ → X → X)
    (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (htrajectory : ∀ᵐ x ∂μ, Continuous fun t => flow t x)
    (hp_top : p ≠ ∞) (l : Filter ℝ) :
    StronglyMeasurableAtFilter
      (fun t => Lp.compMeasurePreserving (flow t) (hpres t) u) l :=
  (koopmanOrbit_continuous u flow hpres htrajectory hp_top).stronglyMeasurableAtFilter
    volume l

end GlobalKoopmanOrbit

end AeTrajectoryContinuity

section BanachCesaro

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- A Banach-valued function with a strong right limit converges to that limit
under one-sided Bochner--Cesàro averaging.

`StronglyMeasurableAtFilter` is the minimal measurability side condition used
by Mathlib's vector-valued fundamental theorem of calculus.  It is analytic
well-formedness, not a disguised secant-limit hypothesis. -/
theorem bochner_cesaro_tendsto_right_of_tendsto
    (f : ℝ → B) (v : B)
    (hmeas : StronglyMeasurableAtFilter f (𝓝[>] (0 : ℝ)))
    (hlimit : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, f s)
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have hderiv :
      HasDerivWithinAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) v (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (a := (0 : ℝ)) (b := (0 : ℝ)) (s := Ici 0) (t := Ioi 0)
      (by simp) hmeas (hlimit.mono_left inf_le_left)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv)
  have hslope_eq :
      slope (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) 0 =
        fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, f s := by
    funext t
    rw [slope_def_module]
    simp
  rw [hslope_eq] at hslope
  simpa only [Ici_sdiff_left] using hslope

/-- The continuous-at-zero formulation of
`bochner_cesaro_tendsto_right_of_tendsto`. -/
theorem bochner_cesaro_tendsto_right
    (f : ℝ → B)
    (hmeas : StronglyMeasurableAtFilter f (𝓝[>] (0 : ℝ)))
    (hcontinuous : ContinuousWithinAt f (Ioi 0) 0) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, f s)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
  bochner_cesaro_tendsto_right_of_tendsto f (f 0) hmeas hcontinuous

/-- If a Banach-valued trajectory satisfies the regular-flow integral
equation, then strong continuity of its advected velocity determines the
right tangent at the initial time. -/
theorem trajectory_secant_tendsto_of_integral_eq
    (advected trajectory : ℝ → B) (initialVelocity : B)
    (hmeas : StronglyMeasurableAtFilter advected (𝓝[>] (0 : ℝ)))
    (hstrong : Tendsto advected (𝓝[>] (0 : ℝ)) (𝓝 initialVelocity))
    (hintegral : ∀ t : ℝ,
      trajectory t - trajectory 0 = ∫ s in (0 : ℝ)..t, advected s) :
    Tendsto (fun t : ℝ => t⁻¹ • (trajectory t - trajectory 0))
      (𝓝[>] (0 : ℝ)) (𝓝 initialVelocity) := by
  have hcesaro := bochner_cesaro_tendsto_right_of_tendsto
    advected initialVelocity hmeas hstrong
  exact hcesaro.congr' <| Filter.Eventually.of_forall fun t => by rw [← hintegral t]

end BanachCesaro

section MeasurePreservingL2Flow

variable {X E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {μ : Measure X}

/-- The initial `L²` tangent of a measure-preserving regular-flow germ.

The hypotheses are precisely the noncircular analytic data of the flow:
measure-preserving time slices, strong right continuity of the transported
velocity to the chosen initial observable, and the Bochner integral equation.
The conclusion is the desired `L²` secant limit. -/
theorem measurePreserving_l2_regularFlow_tangent
    (u : Lp E (2 : ℝ≥0∞) μ)
    (flow : ℝ → X → X) (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (trajectory : ℝ → Lp E (2 : ℝ≥0∞) μ)
    (hmeas : StronglyMeasurableAtFilter
      (fun s => Lp.compMeasurePreserving (flow s) (hpres s) u) (𝓝[>] (0 : ℝ)))
    (hstrong : Tendsto
      (fun s => Lp.compMeasurePreserving (flow s) (hpres s) u)
      (𝓝[>] (0 : ℝ)) (𝓝 u))
    (hintegral : ∀ t : ℝ,
      trajectory t - trajectory 0 =
        ∫ s in (0 : ℝ)..t, Lp.compMeasurePreserving (flow s) (hpres s) u) :
    Tendsto (fun t : ℝ => t⁻¹ • (trajectory t - trajectory 0))
      (𝓝[>] (0 : ℝ)) (𝓝 u) :=
  trajectory_secant_tendsto_of_integral_eq
    (fun s => Lp.compMeasurePreserving (flow s) (hpres s) u)
    trajectory u hmeas hstrong hintegral

/-- Primitive-data version for an arbitrary `L²` velocity.  Both global strong
continuity and Bochner measurability of its Koopman orbit are derived from
almost-everywhere continuity of the state trajectories, measure preservation,
and density of bounded continuous observables.  The a.e. identity at time zero
identifies the strong limit with `u`.  The only remaining regular-flow datum is
the Bochner integral equation itself. -/
theorem continuous_measurePreserving_l2_regularFlow_tangent
    [TopologicalSpace X] [BorelSpace X] [NormalSpace X]
    [IsFiniteMeasure μ] [μ.WeaklyRegular] [SecondCountableTopologyEither X E]
    (u : Lp E (2 : ℝ≥0∞) μ)
    (flow : ℝ → X → X) (hpres : ∀ t, MeasurePreserving (flow t) μ μ)
    (htrajectory : ∀ᵐ x ∂μ, Continuous fun t => flow t x)
    (hflow_zero : flow 0 =ᵐ[μ] id)
    (trajectory : ℝ → Lp E (2 : ℝ≥0∞) μ)
    (hintegral : ∀ t : ℝ,
      trajectory t - trajectory 0 =
        ∫ s in (0 : ℝ)..t,
          Lp.compMeasurePreserving (flow s) (hpres s) u) :
    Tendsto (fun t : ℝ => t⁻¹ • (trajectory t - trajectory 0))
      (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have horbit : Continuous fun t =>
      Lp.compMeasurePreserving (flow t) (hpres t) u :=
    koopmanOrbit_continuous u flow hpres htrajectory (by norm_num)
  have hzero : Lp.compMeasurePreserving (flow 0) (hpres 0) u = u := by
    calc
      Lp.compMeasurePreserving (flow 0) (hpres 0) u =
          Lp.compMeasurePreserving id (MeasurePreserving.id μ) u :=
        VPSP.RegularFlowTangentDomain.lpComposition_independent_of_ae_representative
          u (hpres 0) (MeasurePreserving.id μ) hflow_zero
      _ = u := Lp.compMeasurePreserving_id_apply u
  have hstrong : Tendsto
      (fun t => Lp.compMeasurePreserving (flow t) (hpres t) u)
      (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have h : Tendsto
        (fun t => Lp.compMeasurePreserving (flow t) (hpres t) u)
        (𝓝[>] (0 : ℝ))
        (𝓝 (Lp.compMeasurePreserving (flow 0) (hpres 0) u)) :=
      horbit.continuousAt.mono_left inf_le_left
    rw [hzero] at h
    exact h
  have hmeas : StronglyMeasurableAtFilter
      (fun t => Lp.compMeasurePreserving (flow t) (hpres t) u)
      (𝓝[>] (0 : ℝ)) :=
    horbit.stronglyMeasurableAtFilter volume (𝓝[>] (0 : ℝ))
  exact measurePreserving_l2_regularFlow_tangent
    u flow hpres trajectory hmeas hstrong hintegral

end MeasurePreservingL2Flow

end VPSP.RegularFlowCesaroTangent

#print axioms VPSP.RegularFlowCesaroTangent.eLpNorm_comp_tendsto_of_ae_flow_tendsto
#print axioms VPSP.RegularFlowCesaroTangent.boundedContinuous_koopmanOrbit_continuous
#print axioms VPSP.RegularFlowCesaroTangent.koopmanOrbit_continuous
#print axioms VPSP.RegularFlowCesaroTangent.koopmanOrbit_stronglyMeasurableAtFilter
#print axioms VPSP.RegularFlowCesaroTangent.bochner_cesaro_tendsto_right_of_tendsto
#print axioms VPSP.RegularFlowCesaroTangent.bochner_cesaro_tendsto_right
#print axioms VPSP.RegularFlowCesaroTangent.trajectory_secant_tendsto_of_integral_eq
#print axioms VPSP.RegularFlowCesaroTangent.measurePreserving_l2_regularFlow_tangent
#print axioms VPSP.RegularFlowCesaroTangent.continuous_measurePreserving_l2_regularFlow_tangent
