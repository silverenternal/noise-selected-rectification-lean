import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Research.NoiseSelectedRectification.LawBasedOUEnergy

/-!
# Finite-action paths have a genuine terminal trace

The law-level OU estimate proves a uniform spatial `L²` bound for a
conditional velocity at each fixed time.  That statement is *not* yet an ODE
endpoint theorem: a dynamic plan (or a regular-Lagrangian-flow construction)
is still needed to supply a jointly measurable path velocity.

This file formalizes the next, independent analytic implication.  Once such
a dynamic plan provides a path `γ` satisfying the Bochner integral equation
and a finite quadratic action on the finite time horizon, `γ` has a terminal
trace.  No pointwise decoder field, Doob--Dynkin factorization, or flow
existence is assumed below.
-/

namespace VPSP.FiniteActionPathEndpoint

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

section QuadraticAction

variable {B : Type*} [NormedAddCommGroup B]

/-- On the finite unit-time horizon, quadratic action implies the Bochner
integrability required by the path integral equation.  The measure is
explicitly restricted to time; this is not an assertion that the velocity is
globally integrable on all of `ℝ`. -/
theorem finite_quadratic_action_integrable_on_unit_interval
    (velocity : ℝ → B)
    (haction : MemLp velocity (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn velocity (Icc (0 : ℝ) 1) volume := by
  change Integrable velocity (volume.restrict (Icc (0 : ℝ) 1))
  exact haction.integrable (by norm_num)

/-- The same Hölder consequence on the actual compact preterminal horizon.
This avoids silently identifying an AGS plan on `[0,T]` with a unit-horizon
path: no time rescaling is used in the statement or proof. -/
theorem finite_quadratic_action_integrable_on_compact_interval
    (velocity : ℝ → B) {T : ℝ}
    (haction : MemLp velocity (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn velocity (Icc (0 : ℝ) T) volume := by
  change Integrable velocity (volume.restrict (Icc (0 : ℝ) T))
  exact haction.integrable (by norm_num)

end QuadraticAction

section PathTrace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A curve driven by a finite-quadratic-action velocity has a well-defined
terminal trace.  Its conclusion is relative to the physical time interval;
it makes no claim about continuation beyond `t = 1`.

The integral equation is a genuine hypothesis.  In the OU construction it
must be furnished by a separate superposition/RLF bridge, not inferred from
the fixed-time conditional-expectation estimate in `LawBasedOUEnergy`. -/
theorem terminal_trace_of_finite_quadratic_action
    (trajectory velocity : ℝ → B) (initial : B)
    (haction : MemLp velocity (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1)))
    (htrajectory : ∀ t ∈ Icc (0 : ℝ) 1,
      trajectory t = initial + ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume) :
    Tendsto trajectory (𝓝[Set.Icc (0 : ℝ) 1] 1)
      (𝓝 (initial + ∫ s in Ioc (0 : ℝ) 1, velocity s ∂volume)) := by
  have hintegrable : IntegrableOn velocity (Icc (0 : ℝ) 1) volume :=
    finite_quadratic_action_integrable_on_unit_interval velocity haction
  have hprimitive : ContinuousOn
      (fun t : ℝ => ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume)
      (Icc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive hintegrable
  have hprimitive_at : Tendsto
      (fun t : ℝ => initial + ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume)
      (𝓝[Set.Icc (0 : ℝ) 1] 1)
      (𝓝 (initial + ∫ s in Ioc (0 : ℝ) 1, velocity s ∂volume)) := by
    exact tendsto_const_nhds.add (hprimitive 1 (by norm_num))
  refine hprimitive_at.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (htrajectory t ht).symm

/-- A finite-action integral path has a trace at the genuine compact-strip
endpoint `T`.  This is the form needed after the external superposition
theorem is applied on `[0,T]`, `T<1`; unlike the unit-horizon lemma it does
not conceal that preterminal endpoint behind a normalization. -/
theorem terminal_trace_of_finite_quadratic_action_on_compact_interval
    (trajectory velocity : ℝ → B) (initial : B) {T : ℝ} (hT0 : 0 ≤ T)
    (haction : MemLp velocity (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)))
    (htrajectory : ∀ t ∈ Icc (0 : ℝ) T,
      trajectory t = initial + ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume) :
    Tendsto trajectory (𝓝[Set.Icc (0 : ℝ) T] T)
      (𝓝 (initial + ∫ s in Ioc (0 : ℝ) T, velocity s ∂volume)) := by
  have hintegrable : IntegrableOn velocity (Icc (0 : ℝ) T) volume :=
    finite_quadratic_action_integrable_on_compact_interval velocity haction
  have hprimitive : ContinuousOn
      (fun t : ℝ => ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume)
      (Icc (0 : ℝ) T) :=
    intervalIntegral.continuousOn_primitive hintegrable
  have hprimitive_at : Tendsto
      (fun t : ℝ => initial + ∫ s in Ioc (0 : ℝ) t, velocity s ∂volume)
      (𝓝[Set.Icc (0 : ℝ) T] T)
      (𝓝 (initial + ∫ s in Ioc (0 : ℝ) T, velocity s ∂volume)) := by
    exact tendsto_const_nhds.add (hprimitive T ⟨hT0, le_rfl⟩)
  refine hprimitive_at.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (htrajectory t ht).symm

end PathTrace

end

end VPSP.FiniteActionPathEndpoint

#print axioms VPSP.FiniteActionPathEndpoint.finite_quadratic_action_integrable_on_unit_interval
#print axioms VPSP.FiniteActionPathEndpoint.finite_quadratic_action_integrable_on_compact_interval
#print axioms VPSP.FiniteActionPathEndpoint.terminal_trace_of_finite_quadratic_action
#print axioms VPSP.FiniteActionPathEndpoint.terminal_trace_of_finite_quadratic_action_on_compact_interval
