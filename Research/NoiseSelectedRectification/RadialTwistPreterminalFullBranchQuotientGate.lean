import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Full-branch quotient closure gate for the preterminal zero-refresh problem

The scalar source-tail result and the compact-source kernel bridge are not a
posterior-field limit by themselves.  The missing algebraic assembly is
precise: one needs vector convergence of the retained numerator, scalar
convergence of the retained denominator, and vanishing of the *complete*
outside vector numerator and denominator.  This file proves that these four
facts, with a positive limiting retained denominator, imply convergence of the
actual full radial posterior velocity.

No tail estimate is assumed or hidden here.  In particular, the hypotheses do
not follow from small outside source probability alone; they are the concrete
analytic M4 obligations still to be discharged for a moving, branch-complete
source split.
-/

namespace VPSP.RadialTwistPreterminalFullBranchQuotientGate

open Filter Topology
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity

noncomputable section

/-- Abstract two-component quotient closure.  This is the exact final
algebraic step for a full-branch posterior: unlike a finite-fibre theorem, the
outside component may represent an arbitrary measurable family of branches.
The proof requires convergence of the vector outside term itself, rather than
merely convergence of its source mass. -/
theorem tendsto_fullVelocity_of_component_limits
    {A : Type*} {l : Filter A}
    (coreNumerator outsideNumerator : A → ℝ × ℝ)
    (coreDenominator outsideDenominator : A → ℝ)
    (limitNumerator : ℝ × ℝ) (limitDenominator : ℝ)
    (hcoreNumerator : Tendsto coreNumerator l (𝓝 limitNumerator))
    (houtsideNumerator : Tendsto outsideNumerator l (𝓝 0))
    (hcoreDenominator : Tendsto coreDenominator l (𝓝 limitDenominator))
    (houtsideDenominator : Tendsto outsideDenominator l (𝓝 0))
    (hlimitDenominator : 0 < limitDenominator) :
    Tendsto
      (fun a => fullVelocity (coreNumerator a) (outsideNumerator a)
        (coreDenominator a) (outsideDenominator a))
      l (𝓝 (branchVelocity limitNumerator limitDenominator)) := by
  have hnumerator : Tendsto
      (fun a => coreNumerator a + outsideNumerator a)
      l (𝓝 limitNumerator) := by
    simpa using hcoreNumerator.add houtsideNumerator
  have hdenominator : Tendsto
      (fun a => coreDenominator a + outsideDenominator a)
      l (𝓝 limitDenominator) := by
    simpa using hcoreDenominator.add houtsideDenominator
  have hinverse := hdenominator.inv₀ (ne_of_gt hlimitDenominator)
  simpa [fullVelocity, branchVelocity] using hinverse.smul hnumerator

/-- Component limits with a positive retained limiting denominator give the
uniform denominator floor needed before a quotient estimate can be used.  It
is deliberately a conclusion about the *sum*: neither branch needs a global
pointwise floor. -/
theorem eventually_fullDenominator_ge_half_of_component_limits
    {A : Type*} {l : Filter A}
    (coreDenominator outsideDenominator : A → ℝ)
    (limitDenominator : ℝ)
    (hcoreDenominator : Tendsto coreDenominator l (𝓝 limitDenominator))
    (houtsideDenominator : Tendsto outsideDenominator l (𝓝 0))
    (hlimitDenominator : 0 < limitDenominator) :
    ∀ᶠ a in l,
      limitDenominator / 2 ≤ coreDenominator a + outsideDenominator a := by
  have hsum : Tendsto
      (fun a => coreDenominator a + outsideDenominator a)
      l (𝓝 limitDenominator) := by
    simpa using hcoreDenominator.add houtsideDenominator
  have hhalf : limitDenominator / 2 < limitDenominator := by
    linarith
  filter_upwards [hsum.eventually (Ioi_mem_nhds hhalf)] with a ha
  exact ha.le

/-- Model-specialized M4 closure gate.  The assumptions are exactly the four
missing full-branch analytic limits for one fixed preterminal observation
slice.  When a moving source split proves them, this theorem produces
convergence of the genuine `posteriorVelocity`, not a surrogate core quotient.
-/
theorem tendsto_posteriorVelocity_of_coreOutside_limits
    {A : Type*} {l : Filter A}
    {κ α t : ℝ} (z : ℝ × ℝ) (c : A → ℝ)
    (limitNumerator : ℝ × ℝ) (limitDenominator : ℝ)
    (hc : ∀ᶠ a in l, 0 < c a) (ht : t < 1)
    (hcoreNumerator : Tendsto
      (fun a => corePosteriorNumerator κ α (c a) t z) l (𝓝 limitNumerator))
    (houtsideNumerator : Tendsto
      (fun a => outsidePosteriorNumerator κ α (c a) t z) l (𝓝 0))
    (hcoreDenominator : Tendsto
      (fun a => corePosteriorDenominatorReal κ α (c a) t z)
      l (𝓝 limitDenominator))
    (houtsideDenominator : Tendsto
      (fun a => outsidePosteriorDenominatorReal κ α (c a) t z)
      l (𝓝 0))
    (hlimitDenominator : 0 < limitDenominator) :
    Tendsto (fun a => posteriorVelocity κ (c a) t z) l
      (𝓝 (branchVelocity limitNumerator limitDenominator)) := by
  have hfull := tendsto_fullVelocity_of_component_limits
    (fun a => corePosteriorNumerator κ α (c a) t z)
    (fun a => outsidePosteriorNumerator κ α (c a) t z)
    (fun a => corePosteriorDenominatorReal κ α (c a) t z)
    (fun a => outsidePosteriorDenominatorReal κ α (c a) t z)
    limitNumerator limitDenominator hcoreNumerator houtsideNumerator
    hcoreDenominator houtsideDenominator hlimitDenominator
  apply hfull.congr'
  filter_upwards [hc] with a hca
  exact (posteriorVelocity_eq_fullVelocity (α := α) hca ht z).symm

/-- The same component assumptions supply an eventual positive floor for the
actual normalizing denominator.  This isolates the analytic denominator task:
the proof of the field limit must establish component limits, not insert an
unverified global lower bound. -/
theorem eventually_posteriorDenominatorReal_ge_half_of_coreOutside_limits
    {A : Type*} {l : Filter A}
    {κ α t : ℝ} (z : ℝ × ℝ) (c : A → ℝ)
    (limitDenominator : ℝ)
    (hc : ∀ᶠ a in l, 0 < c a) (ht : t < 1)
    (hcoreDenominator : Tendsto
      (fun a => corePosteriorDenominatorReal κ α (c a) t z)
      l (𝓝 limitDenominator))
    (houtsideDenominator : Tendsto
      (fun a => outsidePosteriorDenominatorReal κ α (c a) t z)
      l (𝓝 0))
    (hlimitDenominator : 0 < limitDenominator) :
    ∀ᶠ a in l, limitDenominator / 2 ≤ posteriorDenominatorReal κ (c a) t z := by
  have hfloor := eventually_fullDenominator_ge_half_of_component_limits
    (fun a => corePosteriorDenominatorReal κ α (c a) t z)
    (fun a => outsidePosteriorDenominatorReal κ α (c a) t z)
    limitDenominator hcoreDenominator houtsideDenominator hlimitDenominator
  filter_upwards [hc, hfloor] with a hca hfloorA
  rw [posteriorDenominatorReal_decomposition (α := α) hca ht z]
  exact hfloorA

end

end VPSP.RadialTwistPreterminalFullBranchQuotientGate

#print axioms
  VPSP.RadialTwistPreterminalFullBranchQuotientGate.tendsto_fullVelocity_of_component_limits
#print axioms
  VPSP.RadialTwistPreterminalFullBranchQuotientGate.eventually_fullDenominator_ge_half_of_component_limits
#print axioms
  VPSP.RadialTwistPreterminalFullBranchQuotientGate.tendsto_posteriorVelocity_of_coreOutside_limits
#print axioms
  VPSP.RadialTwistPreterminalFullBranchQuotientGate.eventually_posteriorDenominatorReal_ge_half_of_coreOutside_limits
