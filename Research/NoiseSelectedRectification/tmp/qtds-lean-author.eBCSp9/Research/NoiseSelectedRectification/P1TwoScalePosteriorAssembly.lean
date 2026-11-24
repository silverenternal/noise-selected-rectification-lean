import Research.NoiseSelectedRectification.P1ActualPosteriorAssembly

/-!
# Finite-head / adaptive-tail two-scale assembly for P1

This is the analytic limit principle needed when a fixed-atlas estimate is
available only on finitely many branches at a time, while the remaining
branches are controlled by a uniform adaptive tail.  It is intentionally a
real-valued numerator theorem: applying it to a posterior requires a literal
reassembly identity and then the separately calibrated quotient theorem from
`P1ActualPosteriorAssembly`.

No convergence is assumed for a frozen selected core.  The order is explicit:
choose `N` from the limiting head and the uniform tail; only then take the
small-refresh limit for that finite head and for the true complement.
-/

namespace VPSP.P1TwoScalePosteriorAssembly

open Filter Topology
open VPSP.P1IntrinsicTubeBudget
open VPSP.P1CountablePlanarTubeMass

noncomputable section

/-- A full numerator has a two-scale decomposition if every finite head has
an explicitly retained adaptive tail and a true complement. -/
def TwoScaleReassembly
    (full : ℝ → ℝ) (fixedHead adaptiveTail complement : ℝ → ℕ → ℝ) : Prop :=
  ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N : ℕ,
    full epsilon = fixedHead epsilon N +
      (adaptiveTail epsilon N + complement epsilon N)

/-- **Two-scale numerator assembly.**  The finite fixed head converges for
each chosen `N`; the adaptive tail is nonnegative and uniformly bounded by a
tail budget which vanishes as `N -> infinity`; and the actual complement
vanishes uniformly in `N`.  Then the full rescaled numerator converges.

The theorem does not invent the tail or complement controls.  For the P1
atlas, the allocated-mass tail theorem supplies the former after an actual
chart construction, while the near-level geometry must supply the latter. -/
theorem twoScaleNumerator_tendsto
    (full : ℝ → ℝ) (fixedHead adaptiveTail complement : ℝ → ℕ → ℝ)
    (headLimit tailBudget : ℕ → ℝ) (fullLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (htailNonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      0 ≤ adaptiveTail epsilon N)
    (htailBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      adaptiveTail epsilon N ≤ tailBudget N)
    (htailLimit : Tendsto tailBudget atTop (𝓝 0))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly full fixedHead adaptiveTail complement) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hquarter : 0 < eta / 4 := by linarith
  rw [Metric.tendsto_atTop] at hheadLimit htailLimit
  rcases hheadLimit (eta / 4) hquarter with ⟨Nhead, hNhead⟩
  rcases htailLimit (eta / 4) hquarter with ⟨Ntail, hNtail⟩
  let N : ℕ := max Nhead Ntail
  have hheadN : dist (headLimit N) fullLimit < eta / 4 :=
    hNhead N (Nat.le_max_left _ _)
  have htailNdist : dist (tailBudget N) 0 < eta / 4 :=
    hNtail N (Nat.le_max_right _ _)
  have htailN : tailBudget N < eta / 4 := by
    have htailNabs : |tailBudget N| < eta / 4 := by
      simpa [Real.dist_eq] using htailNdist
    exact lt_of_le_of_lt (le_abs_self _) htailNabs
  have hfixed : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist (fixedHead epsilon N) (headLimit N) < eta / 4 := by
    exact (Metric.tendsto_nhds.mp (hhead N)) (eta / 4) hquarter
  have hcomp := hcomplement (eta / 4) hquarter
  filter_upwards [hfixed, htailNonneg, htailBound, hcomp, hreassemble] with epsilon
    hfixed_epsilon htail_nonneg_epsilon htail_bound_epsilon hcomp_epsilon hreassemble_epsilon
  rw [Real.dist_eq]
  have hsplit : full epsilon - fullLimit =
      (fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N)) := by
    rw [hreassemble_epsilon N]
    ring
  rw [hsplit]
  have hfixed_abs : |fixedHead epsilon N - headLimit N| < eta / 4 := by
    simpa only [Real.dist_eq] using hfixed_epsilon
  have hhead_abs : |headLimit N - fullLimit| < eta / 4 := by
    simpa only [Real.dist_eq] using hheadN
  have htail_abs : |adaptiveTail epsilon N| < eta / 4 := by
    rw [abs_of_nonneg (htail_nonneg_epsilon N)]
    exact lt_of_le_of_lt (htail_bound_epsilon N) htailN
  have hcomp_abs : |complement epsilon N| < eta / 4 := hcomp_epsilon N
  calc
    |(fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N))| ≤
        |fixedHead epsilon N - headLimit N| +
          (|headLimit N - fullLimit| +
            (|adaptiveTail epsilon N| + |complement epsilon N|)) := by
          calc
            _ ≤ |fixedHead epsilon N - headLimit N| +
                |(headLimit N - fullLimit) +
                  (adaptiveTail epsilon N + complement epsilon N)| :=
              abs_add_le (fixedHead epsilon N - headLimit N)
                ((headLimit N - fullLimit) +
                  (adaptiveTail epsilon N + complement epsilon N))
            _ ≤ |fixedHead epsilon N - headLimit N| +
                (|headLimit N - fullLimit| +
                  |adaptiveTail epsilon N + complement epsilon N|) :=
              add_le_add (le_refl _)
                (abs_add_le (headLimit N - fullLimit)
                  (adaptiveTail epsilon N + complement epsilon N))
            _ ≤ _ :=
              add_le_add (le_refl _) <|
                add_le_add (le_refl _)
                  (abs_add_le (adaptiveTail epsilon N) (complement epsilon N))
    _ < eta := by linarith

/-- Quantitative two-scale numerator remainder at one refresh and one chosen
head.  Unlike the convergence theorem above, this leaves every contribution
visible: fixed-head approximation, limiting-head truncation, adaptive tail,
and the literal complement.  A concrete P1 chart construction can therefore
insert its explicit dependence on refresh, observation, and horizon here
before the calibrated quotient estimate is used. -/
theorem twoScaleNumerator_error_bound
    (full : ℝ → ℝ) (fixedHead adaptiveTail complement : ℝ → ℕ → ℝ)
    (headLimit tailBudget : ℕ → ℝ) (fullLimit epsilon : ℝ) (N : ℕ)
    (htailNonneg : 0 ≤ adaptiveTail epsilon N)
    (htailBound : adaptiveTail epsilon N ≤ tailBudget N)
    (hreassemble : full epsilon = fixedHead epsilon N +
      (adaptiveTail epsilon N + complement epsilon N)) :
    |full epsilon - fullLimit| ≤
      |fixedHead epsilon N - headLimit N| + |headLimit N - fullLimit| +
        tailBudget N + |complement epsilon N| := by
  have htailAbs : |adaptiveTail epsilon N| ≤ tailBudget N := by
    rw [abs_of_nonneg htailNonneg]
    exact htailBound
  have hsplit : full epsilon - fullLimit =
      (fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N)) := by
    rw [hreassemble]
    ring
  rw [hsplit]
  calc
    |(fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N))| ≤
        |fixedHead epsilon N - headLimit N| +
          (|headLimit N - fullLimit| +
            (|adaptiveTail epsilon N| + |complement epsilon N|)) := by
      calc
        _ ≤ |fixedHead epsilon N - headLimit N| +
            |(headLimit N - fullLimit) +
              (adaptiveTail epsilon N + complement epsilon N)| :=
          abs_add_le _ _
        _ ≤ |fixedHead epsilon N - headLimit N| +
            (|headLimit N - fullLimit| +
              |adaptiveTail epsilon N + complement epsilon N|) := by
          gcongr
          exact abs_add_le _ _
        _ ≤ _ := by
          gcongr
          exact abs_add_le _ _
    _ ≤ |fixedHead epsilon N - headLimit N| + |headLimit N - fullLimit| +
        tailBudget N + |complement epsilon N| := by
      linarith

/-- Concrete P1 specialization of the two-scale theorem.  Once an actual
noise-indexed countable atlas provides the coordinate likelihood bound, the
least-index allocated tail and its intrinsic Gaussian budget discharge the
tail half of the two-scale hypotheses automatically.  The remaining inputs
are exactly the finite fixed-head limits, the literal complement decay, and
the full reassembly equality. -/
theorem twoScaleNumerator_tendsto_of_allocatedTail
    {G : Type*} [NormedAddCommGroup G] {geometry : GaussianTubeGeometry}
    (data : CountablePlanarTubeData (G := G) geometry)
    (certificate_budget_summable : Summable (gaussianTubeBudget geometry))
    (full : ℝ → ℝ) (fixedHead complement : ℝ → ℕ → ℝ)
    (headLimit : ℕ → ℝ) (fullLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (hcoordinate_bound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i s, s ∈ data.tangentSet i → ∀ h ∈ Set.Icc (-geometry.normalRadius i)
        (geometry.normalRadius i),
        |(data.derivative i (s, h)).det| * data.ambient epsilon i (data.chart i (s, h)) ≤
          data.tangential i s *
            Real.exp (-(‖data.residual i s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly full fixedHead
      (rescaledAllocatedTail data) complement) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  apply twoScaleNumerator_tendsto full fixedHead (rescaledAllocatedTail data) complement
    headLimit (gaussianTubeBudgetTail geometry) fullLimit hhead hheadLimit
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon N
    exact rescaledAllocatedTail_nonneg data hepsilon N
  · filter_upwards [self_mem_nhdsWithin, hcoordinate_bound] with epsilon hepsilon
      hcoordinate N
    exact rescaledAllocatedTail_le_gaussianTubeBudgetTail data certificate_budget_summable
      epsilon hepsilon hcoordinate N
  · exact gaussianTubeBudgetTail_tendsto_zero geometry certificate_budget_summable
  · exact hcomplement
  · exact hreassemble

/-- **Quadratic-window two-scale specialization.**  A nonlinear planar atlas
is first restricted to the radius on which its normal linear term dominates
the quadratic remainder.  The adaptive tail is then the literal allocated
tail of that restricted atlas, and its summability is derived from the
coupled curvature-to-normal-scale budget.

This theorem deliberately still asks for the finite-head limits, the actual
complement, and the literal reassembly identity.  It therefore prevents the
invalid inference that a local quadratic normal form alone proves a global
posterior limit. -/
theorem twoScaleNumerator_tendsto_of_quadraticAllocatedTail
    {G : Type*} [NormedAddCommGroup G] {geometry : GaussianTubeGeometry}
    (data : QuadraticPlanarTubeRefinement (G := G) geometry)
    (coupled_budget_summable : Summable data.coupledEffectiveBudget)
    (full : ℝ → ℝ) (fixedHead complement : ℝ → ℕ → ℝ)
    (headLimit : ℕ → ℝ) (fullLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (hcoordinate_bound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i s, s ∈ data.base.tangentSet i → ∀ h ∈ Set.Icc (-(data.effectiveRadius i))
        (data.effectiveRadius i),
        |(data.base.derivative i (s, h)).det| * data.base.ambient epsilon i (data.base.chart i (s, h)) ≤
          data.base.tangential i s *
            Real.exp (-(‖data.base.residual i s h‖ ^ 2) / (2 * epsilon ^ 2)))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly full fixedHead
      (rescaledAllocatedTail data.toEffectivePlanarTubeData) complement) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  apply twoScaleNumerator_tendsto_of_allocatedTail data.toEffectivePlanarTubeData
    (data.summable_effectiveBudget_of_summableCoupledBudget coupled_budget_summable)
    full fixedHead complement headLimit fullLimit hhead hheadLimit
  · filter_upwards [hcoordinate_bound] with epsilon hbound
    intro i s hs h hh
    simpa [QuadraticPlanarTubeRefinement.toEffectivePlanarTubeData] using hbound i s hs h hh
  · exact hcomplement
  · exact hreassemble

/-- A scalar complement which is independent of the chosen finite head
automatically supplies the uniform-in-head complement hypothesis required by
the two-scale theorem.  This is deliberately only a bookkeeping lemma: the
analytic work remains proving convergence of the *actual* scalar complement.
It is useful when a residual-gap estimate controls one retained outside
region, while the finite head is changed independently. -/
theorem uniformInIndexComplement_of_tendsto
    (complement : ℝ → ℝ)
    (hcomplement : Tendsto complement (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ _ : ℕ,
      |complement epsilon| < eta := by
  rw [Metric.tendsto_nhds] at hcomplement
  intro eta heta
  filter_upwards [hcomplement eta heta] with epsilon hepsilon _
  simpa only [Real.dist_eq, sub_zero] using hepsilon

/-- **Banach-valued two-scale numerator assembly.**  This is the normed
counterpart of `twoScaleNumerator_tendsto`.  The adaptive tail need not have
a sign after a vector-valued test is inserted; its norm is controlled by the
same scalar budget.  Consequently the theorem retains the legal order
``choose N`` from a scalar tightness bound, then ``epsilon -> 0`` for the
finite head and the actual complement. -/
theorem twoScaleBanachNumerator_tendsto
    {E : Type*} [NormedAddCommGroup E]
    (full : ℝ → E) (fixedHead adaptiveTail complement : ℝ → ℕ → E)
    (headLimit : ℕ → E) (tailBudget : ℕ → ℝ) (fullLimit : E)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 fullLimit))
    (htailBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      ‖adaptiveTail epsilon N‖ ≤ tailBudget N)
    (htailLimit : Tendsto tailBudget atTop (𝓝 0))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, ‖complement epsilon N‖ < eta)
    (hreassemble : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N : ℕ,
      full epsilon = fixedHead epsilon N +
        (adaptiveTail epsilon N + complement epsilon N)) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 fullLimit) := by
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hquarter : 0 < eta / 4 := by linarith
  rw [Metric.tendsto_atTop] at hheadLimit htailLimit
  rcases hheadLimit (eta / 4) hquarter with ⟨Nhead, hNhead⟩
  rcases htailLimit (eta / 4) hquarter with ⟨Ntail, hNtail⟩
  let N : ℕ := max Nhead Ntail
  have hheadN : dist (headLimit N) fullLimit < eta / 4 :=
    hNhead N (Nat.le_max_left _ _)
  have htailNdist : dist (tailBudget N) 0 < eta / 4 :=
    hNtail N (Nat.le_max_right _ _)
  have htailNabs : |tailBudget N| < eta / 4 := by
    simpa [Real.dist_eq] using htailNdist
  have hfixed : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist (fixedHead epsilon N) (headLimit N) < eta / 4 := by
    exact (Metric.tendsto_nhds.mp (hhead N)) (eta / 4) hquarter
  have hcomp := hcomplement (eta / 4) hquarter
  filter_upwards [hfixed, htailBound, hcomp, hreassemble] with epsilon
    hfixed_epsilon htail_bound_epsilon hcomp_epsilon hreassemble_epsilon
  rw [dist_eq_norm]
  have hsplit : full epsilon - fullLimit =
      (fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N)) := by
    rw [hreassemble_epsilon N]
    abel
  rw [hsplit]
  have hfixed_norm : ‖fixedHead epsilon N - headLimit N‖ < eta / 4 := by
    simpa only [dist_eq_norm] using hfixed_epsilon
  have hhead_norm : ‖headLimit N - fullLimit‖ < eta / 4 := by
    simpa only [dist_eq_norm] using hheadN
  have htail_norm : ‖adaptiveTail epsilon N‖ < eta / 4 := by
    exact lt_of_le_of_lt (htail_bound_epsilon N)
      (lt_of_le_of_lt (le_abs_self _) htailNabs)
  have hcomp_norm : ‖complement epsilon N‖ < eta / 4 := hcomp_epsilon N
  calc
    ‖(fixedHead epsilon N - headLimit N) +
        ((headLimit N - fullLimit) +
          (adaptiveTail epsilon N + complement epsilon N))‖ ≤
        ‖fixedHead epsilon N - headLimit N‖ +
          (‖headLimit N - fullLimit‖ +
            (‖adaptiveTail epsilon N‖ + ‖complement epsilon N‖)) := by
          calc
            _ ≤ ‖fixedHead epsilon N - headLimit N‖ +
                ‖(headLimit N - fullLimit) +
                  (adaptiveTail epsilon N + complement epsilon N)‖ :=
              norm_add_le _ _
            _ ≤ ‖fixedHead epsilon N - headLimit N‖ +
                (‖headLimit N - fullLimit‖ +
                  ‖adaptiveTail epsilon N + complement epsilon N‖) := by
              gcongr
              exact norm_add_le _ _
            _ ≤ _ := by
              gcongr
              exact norm_add_le _ _
    _ < eta := by linarith

/-- Posterior normalization after Banach-valued two-scale assembly.  The
vector numerator is never divided as if it were scalar; the calibrated real
denominator acts by its inverse scalar. -/
theorem twoScaleBanachPosteriorObservable_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fullNumerator : ℝ → E) (fixedHead adaptiveTail complement : ℝ → ℕ → E)
    (headLimit : ℕ → E) (tailBudget : ℕ → ℝ) (numeratorLimit : E)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 numeratorLimit))
    (htailBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      ‖adaptiveTail epsilon N‖ ≤ tailBudget N)
    (htailLimit : Tendsto tailBudget atTop (𝓝 0))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, ‖complement epsilon N‖ < eta)
    (hreassemble : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N : ℕ,
      fullNumerator epsilon = fixedHead epsilon N +
        (adaptiveTail epsilon N + complement epsilon N))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => (fullDenominator epsilon)⁻¹ • fullNumerator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 ((denominatorLimit)⁻¹ • numeratorLimit)) := by
  exact VPSP.P1ActualPosteriorAssembly.actualNormalizedBanachObservable_tendsto
    fullNumerator fullDenominator numeratorLimit denominatorLimit
    (twoScaleBanachNumerator_tendsto fullNumerator fixedHead adaptiveTail complement
      headLimit tailBudget numeratorLimit hhead hheadLimit htailBound htailLimit
      hcomplement hreassemble)
    hdenominator hdenominator_ne

/-- The two-scale numerator theorem becomes a posterior-observable theorem
only after the full denominator is calibrated independently.  This keeps the
normalization step outside the fixed/adaptive bookkeeping and preserves the
distinction between a scalar tube bound and a conditional posterior law. -/
theorem twoScalePosteriorObservable_tendsto
    (fullNumerator : ℝ → ℝ) (fixedHead adaptiveTail complement : ℝ → ℕ → ℝ)
    (headLimit tailBudget : ℕ → ℝ) (numeratorLimit : ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hhead : ∀ N : ℕ, Tendsto (fun epsilon : ℝ => fixedHead epsilon N)
      (𝓝[>] (0 : ℝ)) (𝓝 (headLimit N)))
    (hheadLimit : Tendsto headLimit atTop (𝓝 numeratorLimit))
    (htailNonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      0 ≤ adaptiveTail epsilon N)
    (htailBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ N,
      adaptiveTail epsilon N ≤ tailBudget N)
    (htailLimit : Tendsto tailBudget atTop (𝓝 0))
    (hcomplement : ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ N : ℕ, |complement epsilon N| < eta)
    (hreassemble : TwoScaleReassembly fullNumerator fixedHead adaptiveTail complement)
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => fullNumerator epsilon / fullDenominator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit / denominatorLimit)) := by
  exact VPSP.P1ActualPosteriorAssembly.actualNormalizedObservable_tendsto
    fullNumerator fullDenominator numeratorLimit denominatorLimit
    (twoScaleNumerator_tendsto fullNumerator fixedHead adaptiveTail complement
      headLimit tailBudget numeratorLimit hhead hheadLimit htailNonneg htailBound
      htailLimit hcomplement hreassemble)
    hdenominator hdenominator_ne

end

end VPSP.P1TwoScalePosteriorAssembly

#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScaleNumerator_tendsto
#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScaleNumerator_error_bound
#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScaleNumerator_tendsto_of_allocatedTail
#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScaleBanachNumerator_tendsto
#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScaleBanachPosteriorObservable_tendsto
#print axioms VPSP.P1TwoScalePosteriorAssembly.twoScalePosteriorObservable_tendsto
