import Research.NoiseSelectedRectification.P1CountablePlanarTubeMass

/-!
# Actual-posterior countable assembly for P1

The local tube theorems in this directory control real chart-image integrals,
but a posterior theorem must still reassemble those integrals with the
literal contribution of the complement.  This module isolates that last
analytic-to-probabilistic step without treating a selected tube sum as the
full posterior by definition.

The hypotheses deliberately retain three logically distinct inputs:

* a countable family of actual chart contributions with one uniform summable
  bound;
* an equality that identifies their series plus a **real complement** with
  the full (rescaled) numerator; and
* a separately calibrated positive full denominator.

Thus the theorem may be applied only after chart geometry and complement
decay have been proved for a concrete nonlinear posterior.  It supplies no
envelope, chart cover, or denominator lower bound on its own.
-/

namespace VPSP.P1ActualPosteriorAssembly

open Filter Topology

noncomputable section

/-- A literal full numerator is the countable chart sum plus the retained
complement.  This is kept as a named predicate because it is the point at
which a local atlas becomes an assertion about the *actual* posterior rather
than a proxy branch law. -/
def ActualCountableReassembly
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ) : Prop :=
  ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
    full epsilon = (∑' i : ℕ, chart epsilon i) + complement epsilon

/-- Banach-valued version of `ActualCountableReassembly`.  This is the
posterior-law observable interface: a vector-valued full numerator must still
be the literal countable chart sum plus the literal complement before it is
normalized by the scalar evidence. -/
def ActualCountableBanachReassembly
    {E : Type*} [NormedAddCommGroup E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E) : Prop :=
  ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
    full epsilon = (∑' i : ℕ, chart epsilon i) + complement epsilon

/-- **Actual countable numerator assembly.**  If real chart contributions
have a common summable domination and the literal complement vanishes, the
full rescaled numerator converges to the series of chart limits.  The proof
uses countable dominated convergence only after the reassembly equality;
there is no selected-core substitution. -/
theorem actualCountableNumerator_tendsto
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hchart : ∀ i, Tendsto (fun epsilon : ℝ => chart epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartLimit i)))
    (hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chart epsilon i‖ ≤ majorant i)
    (hcomplement : Tendsto complement (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassemble : ActualCountableReassembly full complement chart) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
  have hseries : Tendsto (fun epsilon : ℝ => ∑' i : ℕ, chart epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) :=
    tendsto_tsum_of_dominated_convergence hmajorant hchart hdom
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∑' i : ℕ, chart epsilon i) + complement epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
    simpa using hseries.add hcomplement
  apply hsum.congr'
  filter_upwards [hreassemble] with epsilon hepsilon
  exact hepsilon.symm

/-- **Banach-valued actual countable numerator assembly.**  This is the
vector-observable analogue of `actualCountableNumerator_tendsto`.  It is
useful for posterior-law statements where the observable is carried in a
normed vector space, but it keeps the same proof boundary: domination,
literal reassembly, and literal complement decay must already be proved for
the actual posterior. -/
theorem actualCountableBanachNumerator_tendsto
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (chartLimit : ℕ → E) (majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hchart : ∀ i, Tendsto (fun epsilon : ℝ => chart epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartLimit i)))
    (hdom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chart epsilon i‖ ≤ majorant i)
    (hcomplement : Tendsto complement (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hreassemble : ActualCountableBanachReassembly full complement chart) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
  have hseries : Tendsto (fun epsilon : ℝ => ∑' i : ℕ, chart epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) :=
    tendsto_tsum_of_dominated_convergence hmajorant hchart hdom
  have hsum : Tendsto (fun epsilon : ℝ =>
      (∑' i : ℕ, chart epsilon i) + complement epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
    simpa using hseries.add hcomplement
  apply hsum.congr'
  filter_upwards [hreassemble] with epsilon hepsilon
  exact hepsilon.symm

/-- Exact finite-head/tail form of an actual countable reassembly.  For a
fixed `N`, the first term is the part on which a fixed positive-refresh chart
argument may be used; the shifted series is the residual tail to be handled
by a uniform adaptive envelope.  The identity retains the true complement
and therefore does not turn a selected atlas into the full posterior. -/
theorem actualCountableHeadTailReassembly
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon =
        (∑ i ∈ Finset.range N, chart epsilon i) +
          ((∑' i : ℕ, chart epsilon (i + N)) + complement epsilon) := by
  filter_upwards [hreassemble] with epsilon hepsilon
  have hsplit := (hchartSummable epsilon).sum_add_tsum_nat_add N
  rw [hepsilon]
  linarith

/-- Exact finite-head/tail form when chart summability is known only for
eventually small positive noise.  This is the natural posterior interface:
the reassembly equality itself is already an eventual small-noise statement,
so O2 geometry should not be forced to prove summability for irrelevant
large-noise values. -/
theorem actualCountableHeadTailReassembly_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon =
        (∑ i ∈ Finset.range N, chart epsilon i) +
          ((∑' i : ℕ, chart epsilon (i + N)) + complement epsilon) := by
  filter_upwards [hreassemble, hchartSummable] with epsilon hepsilon hsummable
  have hsplit := hsummable.sum_add_tsum_nat_add N
  rw [hepsilon]
  linarith

/-- Banach-valued exact finite-head/tail form of an actual countable
reassembly.  This is the vector-observable analogue of
`actualCountableHeadTailReassembly`: the full Banach numerator is not
identified with a selected head, but with the head plus the true shifted
tail and literal complement. -/
theorem actualCountableBanachHeadTailReassembly
    {E : Type*} [NormedAddCommGroup E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hreassemble : ActualCountableBanachReassembly full complement chart)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon =
        (∑ i ∈ Finset.range N, chart epsilon i) +
          ((∑' i : ℕ, chart epsilon (i + N)) + complement epsilon) := by
  filter_upwards [hreassemble] with epsilon hepsilon
  have hsplit := (hchartSummable epsilon).sum_add_tsum_nat_add N
  rw [hepsilon, ← hsplit]
  abel

/-- Banach-valued exact finite-head/tail form when chart summability is only
certified eventually at positive small noise.  This avoids imposing a global
summability condition outside the asymptotic regime in which the actual
posterior quotient is calibrated. -/
theorem actualCountableBanachHeadTailReassembly_eventuallySummable
    {E : Type*} [NormedAddCommGroup E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hreassemble : ActualCountableBanachReassembly full complement chart)
    (N : ℕ) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      full epsilon =
        (∑ i ∈ Finset.range N, chart epsilon i) +
          ((∑' i : ℕ, chart epsilon (i + N)) + complement epsilon) := by
  filter_upwards [hreassemble, hchartSummable] with epsilon hepsilon hsummable
  have hsplit := hsummable.sum_add_tsum_nat_add N
  rw [hepsilon, ← hsplit]
  abel

/-- Quantitative actual-numerator error from a finite head, a true countable
tail, and the literal complement.  This is the error-bound counterpart of
`actualCountableHeadTailReassembly`: O2 geometry may prove local chart errors
on a finite head, a uniform shifted-tail bound, and a true complement bound;
only then does the full actual numerator inherit the displayed error. -/
theorem actualCountableHeadTail_error_bound_eventually
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑ i ∈ Finset.range N, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + complementError epsilon := by
  have hheadTail :=
    actualCountableHeadTailReassembly full complement chart hchartSummable hreassemble N
  filter_upwards [hheadTail, hlocal, htail, hcomplement] with
    epsilon hfull hlocal_epsilon htail_epsilon hcomplement_epsilon
  let headActual : ℝ := ∑ i ∈ Finset.range N, chart epsilon i
  let headLimit : ℝ := ∑ i ∈ Finset.range N, chartLimit i
  let shiftedTail : ℝ := ∑' i : ℕ, chart epsilon (i + N)
  let literalComplement : ℝ := complement epsilon
  have hfull_decomp :
      full epsilon - headLimit =
        (headActual - headLimit) + shiftedTail + literalComplement := by
    dsimp [headActual, headLimit, shiftedTail, literalComplement]
    rw [hfull]
    ring
  have hhead_eq :
      headActual - headLimit =
        ∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i) := by
    dsimp [headActual, headLimit]
    rw [Finset.sum_sub_distrib]
  have hhead_abs :
      |headActual - headLimit| ≤
        ∑ i ∈ Finset.range N, localError epsilon i := by
    calc
      |headActual - headLimit| =
          |∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i)| := by
            rw [hhead_eq]
      _ ≤ ∑ i ∈ Finset.range N, |chart epsilon i - chartLimit i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, localError epsilon i := by
          exact Finset.sum_le_sum fun i hi => hlocal_epsilon i hi
  have htri :
      |(headActual - headLimit) + shiftedTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |literalComplement| := by
    calc
      |(headActual - headLimit) + shiftedTail + literalComplement| =
          |((headActual - headLimit) + shiftedTail) + literalComplement| := by ring
      _ ≤ |(headActual - headLimit) + shiftedTail| + |literalComplement| :=
          abs_add_le _ _
      _ ≤ (|headActual - headLimit| + |shiftedTail|) + |literalComplement| := by
          gcongr
          exact abs_add_le _ _
      _ = |headActual - headLimit| + |shiftedTail| + |literalComplement| := by ring
  rw [hfull_decomp]
  calc
    |(headActual - headLimit) + shiftedTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |literalComplement| := htri
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + complementError epsilon := by
        gcongr

/-- Same quantitative finite-head numerator error as
`actualCountableHeadTail_error_bound_eventually`, but with chart summability
required only eventually at positive small noise.  This is the version that
matches nonlinear posterior geometry: local chart summability is derived on
the certified small-noise window, not for every real noise parameter. -/
theorem actualCountableHeadTail_error_bound_eventually_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑ i ∈ Finset.range N, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + complementError epsilon := by
  have hheadTail :=
    actualCountableHeadTailReassembly_eventuallySummable full complement chart
      hchartSummable hreassemble N
  filter_upwards [hheadTail, hlocal, htail, hcomplement] with
    epsilon hfull hlocal_epsilon htail_epsilon hcomplement_epsilon
  let headActual : ℝ := ∑ i ∈ Finset.range N, chart epsilon i
  let headLimit : ℝ := ∑ i ∈ Finset.range N, chartLimit i
  let shiftedTail : ℝ := ∑' i : ℕ, chart epsilon (i + N)
  let literalComplement : ℝ := complement epsilon
  have hfull_decomp :
      full epsilon - headLimit =
        (headActual - headLimit) + shiftedTail + literalComplement := by
    dsimp [headActual, headLimit, shiftedTail, literalComplement]
    rw [hfull]
    ring
  have hhead_eq :
      headActual - headLimit =
        ∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i) := by
    dsimp [headActual, headLimit]
    rw [Finset.sum_sub_distrib]
  have hhead_abs :
      |headActual - headLimit| ≤
        ∑ i ∈ Finset.range N, localError epsilon i := by
    calc
      |headActual - headLimit| =
          |∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i)| := by
            rw [hhead_eq]
      _ ≤ ∑ i ∈ Finset.range N, |chart epsilon i - chartLimit i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, localError epsilon i := by
          exact Finset.sum_le_sum fun i hi => hlocal_epsilon i hi
  have htri :
      |(headActual - headLimit) + shiftedTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |literalComplement| := by
    calc
      |(headActual - headLimit) + shiftedTail + literalComplement| =
          |((headActual - headLimit) + shiftedTail) + literalComplement| := by ring
      _ ≤ |(headActual - headLimit) + shiftedTail| + |literalComplement| :=
          abs_add_le _ _
      _ ≤ (|headActual - headLimit| + |shiftedTail|) + |literalComplement| := by
          gcongr
          exact abs_add_le _ _
      _ = |headActual - headLimit| + |shiftedTail| + |literalComplement| := by ring
  rw [hfull_decomp]
  calc
    |(headActual - headLimit) + shiftedTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |literalComplement| := htri
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + complementError epsilon := by
        gcongr

/-- Quantitative error against the **full** countable limiting numerator.
Compared with `actualCountableHeadTail_error_bound_eventually`, this exposes
the additional deterministic limit-tail term.  It is the target form for O2:
to control the actual numerator against its posterior-law limit, geometry
must control the finite local chart errors, the finite-noise tail, the
limiting tail, and the literal complement separately. -/
theorem actualCountableHeadTail_tsum_error_bound_eventually
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError limitTailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hlimitSummable : Summable chartLimit)
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hlimitTail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartLimit (i + N)| ≤ limitTailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + limitTailError epsilon + complementError epsilon := by
  have hheadTail :=
    actualCountableHeadTailReassembly full complement chart hchartSummable hreassemble N
  filter_upwards [hheadTail, hlocal, htail, hlimitTail, hcomplement] with
    epsilon hfull hlocal_epsilon htail_epsilon hlimitTail_epsilon hcomplement_epsilon
  let headActual : ℝ := ∑ i ∈ Finset.range N, chart epsilon i
  let headLimit : ℝ := ∑ i ∈ Finset.range N, chartLimit i
  let shiftedTail : ℝ := ∑' i : ℕ, chart epsilon (i + N)
  let shiftedLimitTail : ℝ := ∑' i : ℕ, chartLimit (i + N)
  let literalComplement : ℝ := complement epsilon
  have hlimit_split :
      (∑' i : ℕ, chartLimit i) = headLimit + shiftedLimitTail := by
    dsimp [headLimit, shiftedLimitTail]
    exact (hlimitSummable.sum_add_tsum_nat_add N).symm
  have hfull_decomp :
      full epsilon - (∑' i : ℕ, chartLimit i) =
        (headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement := by
    dsimp [headActual, headLimit, shiftedTail, shiftedLimitTail, literalComplement]
    rw [hfull, hlimit_split]
    ring
  have hhead_eq :
      headActual - headLimit =
        ∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i) := by
    dsimp [headActual, headLimit]
    rw [Finset.sum_sub_distrib]
  have hhead_abs :
      |headActual - headLimit| ≤
        ∑ i ∈ Finset.range N, localError epsilon i := by
    calc
      |headActual - headLimit| =
          |∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i)| := by
            rw [hhead_eq]
      _ ≤ ∑ i ∈ Finset.range N, |chart epsilon i - chartLimit i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, localError epsilon i := by
          exact Finset.sum_le_sum fun i hi => hlocal_epsilon i hi
  have htri :
      |(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := by
    calc
      |(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement| =
          |(((headActual - headLimit) + shiftedTail) - shiftedLimitTail) +
            literalComplement| := by ring
      _ ≤ |((headActual - headLimit) + shiftedTail) - shiftedLimitTail| +
          |literalComplement| :=
          abs_add_le _ _
      _ ≤ (|(headActual - headLimit) + shiftedTail| + |shiftedLimitTail|) +
          |literalComplement| := by
          gcongr
          simpa [sub_eq_add_neg] using abs_add_le ((headActual - headLimit) + shiftedTail)
            (-shiftedLimitTail)
      _ ≤ ((|headActual - headLimit| + |shiftedTail|) + |shiftedLimitTail|) +
          |literalComplement| := by
          gcongr
          exact abs_add_le _ _
      _ = |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := by ring
  rw [hfull_decomp]
  calc
    |(headActual - headLimit) + shiftedTail - shiftedLimitTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := htri
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + limitTailError epsilon + complementError epsilon := by
        gcongr

/-- Same full limiting-numerator error bound as
`actualCountableHeadTail_tsum_error_bound_eventually`, but with chart
summability required only eventually at positive small noise.  This is the
preferred quantitative bridge once a noncompact atlas certificate has
derived eventual chart summability from one geometric integral. -/
theorem actualCountableHeadTail_tsum_error_bound_eventually_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError limitTailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hlimitSummable : Summable chartLimit)
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hlimitTail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartLimit (i + N)| ≤ limitTailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + limitTailError epsilon + complementError epsilon := by
  have hheadTail :=
    actualCountableHeadTailReassembly_eventuallySummable full complement chart
      hchartSummable hreassemble N
  filter_upwards [hheadTail, hlocal, htail, hlimitTail, hcomplement] with
    epsilon hfull hlocal_epsilon htail_epsilon hlimitTail_epsilon hcomplement_epsilon
  let headActual : ℝ := ∑ i ∈ Finset.range N, chart epsilon i
  let headLimit : ℝ := ∑ i ∈ Finset.range N, chartLimit i
  let shiftedTail : ℝ := ∑' i : ℕ, chart epsilon (i + N)
  let shiftedLimitTail : ℝ := ∑' i : ℕ, chartLimit (i + N)
  let literalComplement : ℝ := complement epsilon
  have hlimit_split :
      (∑' i : ℕ, chartLimit i) = headLimit + shiftedLimitTail := by
    dsimp [headLimit, shiftedLimitTail]
    exact (hlimitSummable.sum_add_tsum_nat_add N).symm
  have hfull_decomp :
      full epsilon - (∑' i : ℕ, chartLimit i) =
        (headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement := by
    dsimp [headActual, headLimit, shiftedTail, shiftedLimitTail, literalComplement]
    rw [hfull, hlimit_split]
    ring
  have hhead_eq :
      headActual - headLimit =
        ∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i) := by
    dsimp [headActual, headLimit]
    rw [Finset.sum_sub_distrib]
  have hhead_abs :
      |headActual - headLimit| ≤
        ∑ i ∈ Finset.range N, localError epsilon i := by
    calc
      |headActual - headLimit| =
          |∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i)| := by
            rw [hhead_eq]
      _ ≤ ∑ i ∈ Finset.range N, |chart epsilon i - chartLimit i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, localError epsilon i := by
          exact Finset.sum_le_sum fun i hi => hlocal_epsilon i hi
  have htri :
      |(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := by
    calc
      |(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement| =
          |(((headActual - headLimit) + shiftedTail) - shiftedLimitTail) +
            literalComplement| := by ring
      _ ≤ |((headActual - headLimit) + shiftedTail) - shiftedLimitTail| +
          |literalComplement| :=
          abs_add_le _ _
      _ ≤ (|(headActual - headLimit) + shiftedTail| + |shiftedLimitTail|) +
          |literalComplement| := by
          gcongr
          simpa [sub_eq_add_neg] using abs_add_le ((headActual - headLimit) + shiftedTail)
            (-shiftedLimitTail)
      _ ≤ ((|headActual - headLimit| + |shiftedTail|) + |shiftedLimitTail|) +
          |literalComplement| := by
          gcongr
          exact abs_add_le _ _
      _ = |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := by ring
  rw [hfull_decomp]
  calc
    |(headActual - headLimit) + shiftedTail - shiftedLimitTail + literalComplement| ≤
        |headActual - headLimit| + |shiftedTail| + |shiftedLimitTail| +
          |literalComplement| := htri
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + limitTailError epsilon + complementError epsilon := by
        gcongr

/-- Deterministic limiting-tail bound from a summable nonnegative majorant.
This is the missing limit-side counterpart to the finite-noise tail bound in
`actualCountableHeadTail_tsum_error_bound_eventually`: the limiting series
tail is not an extra analytic oracle once the chart limits have a genuine
summable norm majorant. -/
theorem limitTail_abs_le_majorant_tail
    (chartLimit majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (N : ℕ) :
    |∑' i : ℕ, chartLimit (i + N)| ≤ ∑' i : ℕ, majorant (i + N) := by
  have hmajorant_tail_summable : Summable (fun i : ℕ => majorant (i + N)) :=
    (summable_nat_add_iff N).2 hmajorant
  have _ : ∀ i : ℕ, 0 ≤ majorant (i + N) := fun i => hmajorant_nonneg (i + N)
  calc
    |∑' i : ℕ, chartLimit (i + N)| =
        ‖∑' i : ℕ, chartLimit (i + N)‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∑' i : ℕ, majorant (i + N) := by
      exact tsum_of_norm_bounded
        (f := fun i : ℕ => chartLimit (i + N))
        (g := fun i : ℕ => majorant (i + N))
        hmajorant_tail_summable.hasSum
        (fun i : ℕ => by
          rw [Real.norm_eq_abs]
          exact hlimit_le (i + N))

/-- Banach-valued deterministic limiting-tail bound from a summable
nonnegative majorant.  This is the vector-observable counterpart of
`limitTail_abs_le_majorant_tail`; the limiting vector tail is controlled by
the same scalar geometric tail. -/
theorem limitTail_norm_le_majorant_tail
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (chartLimit : ℕ → E) (majorant : ℕ → ℝ)
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, ‖chartLimit i‖ ≤ majorant i)
    (N : ℕ) :
    ‖∑' i : ℕ, chartLimit (i + N)‖ ≤ ∑' i : ℕ, majorant (i + N) := by
  have hmajorant_tail_summable : Summable (fun i : ℕ => majorant (i + N)) :=
    (summable_nat_add_iff N).2 hmajorant
  have _ : ∀ i : ℕ, 0 ≤ majorant (i + N) := fun i => hmajorant_nonneg (i + N)
  exact tsum_of_norm_bounded
    (f := fun i : ℕ => chartLimit (i + N))
    (g := fun i : ℕ => majorant (i + N))
    hmajorant_tail_summable.hasSum
    (fun i : ℕ => hlimit_le (i + N))

/-- The deterministic majorant tail in
`limitTail_abs_le_majorant_tail` vanishes as the finite head grows.  This
separates the N-then-epsilon choice in the final O2 proof from the
finite-noise local remainder estimates. -/
theorem tendsto_majorant_tail_zero
    (majorant : ℕ → ℝ) (hmajorant : Summable majorant) :
    Tendsto (fun N : ℕ => ∑' i : ℕ, majorant (i + N)) atTop (𝓝 0) :=
  VPSP.P1CountablePlanarTubeMass.tendsto_tsum_nat_add_of_summable majorant hmajorant

/-- Full limiting-numerator error bound with the deterministic limit-tail
already discharged by a summable chart-limit majorant.  This is the
preferred O2 interface: geometry supplies one limiting majorant, while the
finite-noise proof supplies the finite-head local errors, actual shifted
tail, and literal complement. -/
theorem actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := by
  have hlimitSummable : Summable chartLimit := by
    exact hmajorant.of_norm_bounded
      (fun i : ℕ => by
        rw [Real.norm_eq_abs]
        exact hlimit_le i)
  have hlimitTail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartLimit (i + N)| ≤
        (fun _ : ℝ => ∑' i : ℕ, majorant (i + N)) epsilon :=
    Eventually.of_forall fun _epsilon =>
      limitTail_abs_le_majorant_tail chartLimit majorant
        hmajorant hmajorant_nonneg hlimit_le N
  exact actualCountableHeadTail_tsum_error_bound_eventually
    full complement chart chartLimit localError tailError
    (fun _epsilon : ℝ => ∑' i : ℕ, majorant (i + N)) complementError
    hchartSummable hlimitSummable hreassemble N hlocal htail
    hlimitTail hcomplement

/-- Preferred limiting-numerator error bound with the deterministic
limit-tail discharged by a summable chart-limit majorant and chart
summability required only eventually at positive small noise.  This is the
direct match for `NoncompactAtlasDerivedTailCertificate`, whose local coarea
bound derives small-noise summability only on its certified window. -/
theorem actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := by
  have hlimitSummable : Summable chartLimit := by
    exact hmajorant.of_norm_bounded
      (fun i : ℕ => by
        rw [Real.norm_eq_abs]
        exact hlimit_le i)
  have hlimitTail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartLimit (i + N)| ≤
        (fun _ : ℝ => ∑' i : ℕ, majorant (i + N)) epsilon :=
    Eventually.of_forall fun _epsilon =>
      limitTail_abs_le_majorant_tail chartLimit majorant
        hmajorant hmajorant_nonneg hlimit_le N
  exact actualCountableHeadTail_tsum_error_bound_eventually_eventuallySummable
    full complement chart chartLimit localError tailError
    (fun _epsilon : ℝ => ∑' i : ℕ, majorant (i + N)) complementError
    hchartSummable hlimitSummable hreassemble N hlocal htail
    hlimitTail hcomplement

/-- N-then-epsilon form of the preferred limiting-numerator error bound.
For any target deterministic-tail tolerance `eta`, a finite head can be
chosen from the summable chart-limit majorant.  After that choice, the full
actual numerator is controlled by the finite-head local errors, the actual
finite-noise shifted tail for that head, the tolerance `eta`, and the
literal complement.  This is the quantitative shape needed by the final O2
proof: the limiting-tail choice is made before the small-noise chart
arguments. -/
theorem exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
  have htailLimit := tendsto_majorant_tail_zero majorant hmajorant
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp htailLimit) eta heta)
  have hmajorantTail_le_eta : (∑' i : ℕ, majorant (i + N)) ≤ eta := by
    have hdist : dist (∑' i : ℕ, majorant (i + N)) 0 < eta := hN N le_rfl
    have habs : |∑' i : ℕ, majorant (i + N)| < eta := by
      simpa [Real.dist_eq] using hdist
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) habs)
  refine ⟨N, ?_⟩
  have hbound :=
    actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
      full complement chart chartLimit majorant localError (tailError N)
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble N (hlocal N) (htail N) hcomplement
  filter_upwards [hbound] with epsilon hbound_epsilon
  calc
    |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := hbound_epsilon
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
        gcongr

/-- N-then-epsilon form of the preferred limiting-numerator error bound,
with chart summability required only eventually at positive small noise.
This is the direct scalar entry point for a noncompact atlas certificate:
the finite head is chosen from the limiting majorant, then small-noise
summability and tail control are supplied on the certified window. -/
theorem exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
  have htailLimit := tendsto_majorant_tail_zero majorant hmajorant
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp htailLimit) eta heta)
  have hmajorantTail_le_eta : (∑' i : ℕ, majorant (i + N)) ≤ eta := by
    have hdist : dist (∑' i : ℕ, majorant (i + N)) 0 < eta := hN N le_rfl
    have habs : |∑' i : ℕ, majorant (i + N)| < eta := by
      simpa [Real.dist_eq] using hdist
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) habs)
  refine ⟨N, ?_⟩
  have hbound :=
    actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
      full complement chart chartLimit majorant localError (tailError N)
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble N (hlocal N) (htail N) hcomplement
  filter_upwards [hbound] with epsilon hbound_epsilon
  calc
    |full epsilon - ∑' i : ℕ, chartLimit i| ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := hbound_epsilon
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
        gcongr

/-- Convergence form of the preferred actual-numerator assembly interface.
The geometry side no longer has to reprove a Tannery-style argument once it
has produced the three genuine small-noise inputs: finite-head local errors
vanish, the chosen actual shifted tail vanishes, and the literal complement
vanishes.  The deterministic limiting tail is still chosen first from the
summable chart-limit majorant, preserving the legal `N`-then-`epsilon`
order. -/
theorem actualCountableNumerator_tendsto_of_head_tail_errors_majorant
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hhalf_pos : 0 < eta / 2 := by linarith
  have hlocal_sum_all : ∀ N : ℕ, Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro M
    induction M with
    | zero =>
        simp
    | succ M ih =>
        have hnext := hlocalError_tendsto M
        have hsum := ih.add hnext
        simpa [Finset.sum_range_succ] using hsum
  obtain ⟨N, hbound⟩ :=
    exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
      full complement chart chartLimit majorant localError tailError
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble hlocal htail hcomplement hhalf_pos
  have hlocal_sum : Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlocal_sum_all N
  have hupper : Tendsto
      (fun epsilon : ℝ =>
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (eta / 2)) := by
    have hsum_tail := hlocal_sum.add (htailError_tendsto N)
    have hwith_const := hsum_tail.add (tendsto_const_nhds (x := eta / 2))
    have hall := hwith_const.add hcomplementError_tendsto
    simpa [add_assoc] using hall
  have hupper_eventually :
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        dist ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
          (eta / 2) < eta / 2 :=
    (Metric.tendsto_nhds.mp hupper) (eta / 2) hhalf_pos
  filter_upwards [hbound, hupper_eventually] with epsilon hbound_epsilon hupper_epsilon
  rw [Real.dist_eq]
  have hupper_abs :
      |((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| <
        eta / 2 := by
    simpa [Real.dist_eq] using hupper_epsilon
  have hupper_lt :
      (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon < eta := by
    have hle :
        ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2 ≤
          |((∑ i ∈ Finset.range N, localError epsilon i) +
            tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| :=
      le_abs_self _
    linarith
  exact lt_of_le_of_lt hbound_epsilon hupper_lt

/-- Convergence form of the preferred actual-numerator assembly interface,
with chart summability required only eventually at positive small noise.
This theorem is the scalar convergence endpoint matching the noncompact
atlas certificate: local coarea gives eventual summability and actual tail
control on the small-noise window, while the limiting majorant controls the
deterministic chart-limit tail. -/
theorem actualCountableNumerator_tendsto_of_head_tail_errors_majorant_eventuallySummable
    (full complement : ℝ → ℝ) (chart : ℝ → ℕ → ℝ)
    (chartLimit majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, |chartLimit i| ≤ majorant i)
    (hreassemble : ActualCountableReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      |chart epsilon i - chartLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chart epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |complement epsilon| ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hhalf_pos : 0 < eta / 2 := by linarith
  have hlocal_sum_all : ∀ N : ℕ, Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro M
    induction M with
    | zero =>
        simp
    | succ M ih =>
        have hnext := hlocalError_tendsto M
        have hsum := ih.add hnext
        simpa [Finset.sum_range_succ] using hsum
  obtain ⟨N, hbound⟩ :=
    exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
      full complement chart chartLimit majorant localError tailError
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble hlocal htail hcomplement hhalf_pos
  have hlocal_sum : Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlocal_sum_all N
  have hupper : Tendsto
      (fun epsilon : ℝ =>
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (eta / 2)) := by
    have hsum_tail := hlocal_sum.add (htailError_tendsto N)
    have hwith_const := hsum_tail.add (tendsto_const_nhds (x := eta / 2))
    have hall := hwith_const.add hcomplementError_tendsto
    simpa [add_assoc] using hall
  have hupper_eventually :
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        dist ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
          (eta / 2) < eta / 2 :=
    (Metric.tendsto_nhds.mp hupper) (eta / 2) hhalf_pos
  filter_upwards [hbound, hupper_eventually] with epsilon hbound_epsilon hupper_epsilon
  rw [Real.dist_eq]
  have hupper_abs :
      |((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| <
        eta / 2 := by
    simpa [Real.dist_eq] using hupper_epsilon
  have hupper_lt :
      (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon < eta := by
    have hle :
        ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2 ≤
          |((∑ i ∈ Finset.range N, localError epsilon i) +
            tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| :=
      le_abs_self _
    linarith
  exact lt_of_le_of_lt hbound_epsilon hupper_lt

/-- Banach-valued full limiting-numerator error bound with deterministic
limit-tail discharged by a summable chart-limit majorant.  This is the
vector-observable analogue of
`actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant`:
future O2 geometry supplies finite-head vector local errors, actual vector
tail, literal vector complement, and one scalar limiting majorant. -/
theorem actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (chartLimit : ℕ → E) (majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, ‖chartLimit i‖ ≤ majorant i)
    (hreassemble : ActualCountableBanachReassembly full complement chart)
    (N : ℕ)
    (hlocal : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      ‖chart epsilon i - chartLimit i‖ ≤ localError epsilon i)
    (htail : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∑' i : ℕ, chart epsilon (i + N)‖ ≤ tailError epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖complement epsilon‖ ≤ complementError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖full epsilon - ∑' i : ℕ, chartLimit i‖ ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := by
  have hlimitSummable : Summable chartLimit := by
    exact hmajorant.of_norm_bounded hlimit_le
  have hheadTail :=
    actualCountableBanachHeadTailReassembly full complement chart
      hchartSummable hreassemble N
  filter_upwards [hheadTail, hlocal, htail, hcomplement] with
    epsilon hfull hlocal_epsilon htail_epsilon hcomplement_epsilon
  let headActual : E := ∑ i ∈ Finset.range N, chart epsilon i
  let headLimit : E := ∑ i ∈ Finset.range N, chartLimit i
  let shiftedTail : E := ∑' i : ℕ, chart epsilon (i + N)
  let shiftedLimitTail : E := ∑' i : ℕ, chartLimit (i + N)
  let literalComplement : E := complement epsilon
  have hlimit_split :
      (∑' i : ℕ, chartLimit i) = headLimit + shiftedLimitTail := by
    dsimp [headLimit, shiftedLimitTail]
    exact (hlimitSummable.sum_add_tsum_nat_add N).symm
  have hfull_decomp :
      full epsilon - (∑' i : ℕ, chartLimit i) =
        (headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement := by
    dsimp [headActual, headLimit, shiftedTail, shiftedLimitTail, literalComplement]
    rw [hfull, hlimit_split]
    abel
  have hhead_eq :
      headActual - headLimit =
        ∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i) := by
    dsimp [headActual, headLimit]
    rw [Finset.sum_sub_distrib]
  have hhead_norm :
      ‖headActual - headLimit‖ ≤
        ∑ i ∈ Finset.range N, localError epsilon i := by
    calc
      ‖headActual - headLimit‖ =
          ‖∑ i ∈ Finset.range N, (chart epsilon i - chartLimit i)‖ := by
            rw [hhead_eq]
      _ ≤ ∑ i ∈ Finset.range N, ‖chart epsilon i - chartLimit i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range N, localError epsilon i := by
          exact Finset.sum_le_sum fun i hi => hlocal_epsilon i hi
  have hlimitTail_norm :
      ‖shiftedLimitTail‖ ≤ ∑' i : ℕ, majorant (i + N) := by
    dsimp [shiftedLimitTail]
    exact limitTail_norm_le_majorant_tail chartLimit majorant
      hmajorant hmajorant_nonneg hlimit_le N
  have htri :
      ‖(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement‖ ≤
        ‖headActual - headLimit‖ + ‖shiftedTail‖ + ‖shiftedLimitTail‖ +
          ‖literalComplement‖ := by
    calc
      ‖(headActual - headLimit) + shiftedTail - shiftedLimitTail +
          literalComplement‖ =
          ‖(((headActual - headLimit) + shiftedTail) - shiftedLimitTail) +
            literalComplement‖ := by abel
      _ ≤ ‖((headActual - headLimit) + shiftedTail) - shiftedLimitTail‖ +
          ‖literalComplement‖ :=
          norm_add_le _ _
      _ ≤ (‖(headActual - headLimit) + shiftedTail‖ + ‖shiftedLimitTail‖) +
          ‖literalComplement‖ := by
          gcongr
          simpa [sub_eq_add_neg, norm_neg] using
            norm_add_le ((headActual - headLimit) + shiftedTail) (-shiftedLimitTail)
      _ ≤ ((‖headActual - headLimit‖ + ‖shiftedTail‖) + ‖shiftedLimitTail‖) +
          ‖literalComplement‖ := by
          gcongr
          exact norm_add_le _ _
      _ = ‖headActual - headLimit‖ + ‖shiftedTail‖ + ‖shiftedLimitTail‖ +
          ‖literalComplement‖ := by ring
  rw [hfull_decomp]
  calc
    ‖(headActual - headLimit) + shiftedTail - shiftedLimitTail + literalComplement‖ ≤
        ‖headActual - headLimit‖ + ‖shiftedTail‖ + ‖shiftedLimitTail‖ +
          ‖literalComplement‖ := htri
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := by
        gcongr

/-- N-then-epsilon Banach-valued form of the preferred limiting-numerator
error bound.  The deterministic vector limiting tail is selected from the
same scalar majorant before small-noise estimates are invoked. -/
theorem exists_head_actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (chartLimit : ℕ → E) (majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, ‖chartLimit i‖ ≤ majorant i)
    (hreassemble : ActualCountableBanachReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      ‖chart epsilon i - chartLimit i‖ ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∑' i : ℕ, chart epsilon (i + N)‖ ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖complement epsilon‖ ≤ complementError epsilon)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖full epsilon - ∑' i : ℕ, chartLimit i‖ ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
  have htailLimit := tendsto_majorant_tail_zero majorant hmajorant
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp htailLimit) eta heta)
  have hmajorantTail_le_eta : (∑' i : ℕ, majorant (i + N)) ≤ eta := by
    have hdist : dist (∑' i : ℕ, majorant (i + N)) 0 < eta := hN N le_rfl
    have habs : |∑' i : ℕ, majorant (i + N)| < eta := by
      simpa [Real.dist_eq] using hdist
    exact le_of_lt (lt_of_le_of_lt (le_abs_self _) habs)
  refine ⟨N, ?_⟩
  have hbound :=
    actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
      full complement chart chartLimit majorant localError (tailError N)
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble N (hlocal N) (htail N) hcomplement
  filter_upwards [hbound] with epsilon hbound_epsilon
  calc
    ‖full epsilon - ∑' i : ℕ, chartLimit i‖ ≤
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + (∑' i : ℕ, majorant (i + N)) +
            complementError epsilon := hbound_epsilon
    _ ≤ (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta + complementError epsilon := by
        gcongr

/-- Convergence form of the Banach-valued preferred actual-numerator
assembly interface.  This is the law-level vector analogue of
`actualCountableNumerator_tendsto_of_head_tail_errors_majorant`. -/
theorem actualCountableBanachNumerator_tendsto_of_head_tail_errors_majorant
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (full complement : ℝ → E) (chart : ℝ → ℕ → E)
    (chartLimit : ℕ → E) (majorant : ℕ → ℝ) (localError : ℝ → ℕ → ℝ)
    (tailError : ℕ → ℝ → ℝ) (complementError : ℝ → ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chart epsilon))
    (hmajorant : Summable majorant)
    (hmajorant_nonneg : ∀ i, 0 ≤ majorant i)
    (hlimit_le : ∀ i, ‖chartLimit i‖ ≤ majorant i)
    (hreassemble : ActualCountableBanachReassembly full complement chart)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range N,
      ‖chart epsilon i - chartLimit i‖ ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∑' i : ℕ, chart epsilon (i + N)‖ ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖complement epsilon‖ ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto full (𝓝[>] (0 : ℝ)) (𝓝 (∑' i : ℕ, chartLimit i)) := by
  rw [Metric.tendsto_nhds]
  intro eta heta
  have hhalf_pos : 0 < eta / 2 := by linarith
  have hlocal_sum_all : ∀ N : ℕ, Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro M
    induction M with
    | zero =>
        simp
    | succ M ih =>
        have hnext := hlocalError_tendsto M
        have hsum := ih.add hnext
        simpa [Finset.sum_range_succ] using hsum
  obtain ⟨N, hbound⟩ :=
    exists_head_actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
      full complement chart chartLimit majorant localError tailError
      complementError hchartSummable hmajorant hmajorant_nonneg hlimit_le
      hreassemble hlocal htail hcomplement hhalf_pos
  have hlocal_sum : Tendsto
      (fun epsilon : ℝ => ∑ i ∈ Finset.range N, localError epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlocal_sum_all N
  have hupper : Tendsto
      (fun epsilon : ℝ =>
        (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (eta / 2)) := by
    have hsum_tail := hlocal_sum.add (htailError_tendsto N)
    have hwith_const := hsum_tail.add (tendsto_const_nhds (x := eta / 2))
    have hall := hwith_const.add hcomplementError_tendsto
    simpa [add_assoc] using hall
  have hupper_eventually :
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        dist ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon)
          (eta / 2) < eta / 2 :=
    (Metric.tendsto_nhds.mp hupper) (eta / 2) hhalf_pos
  filter_upwards [hbound, hupper_eventually] with epsilon hbound_epsilon hupper_epsilon
  rw [dist_eq_norm]
  have hupper_abs :
      |((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| <
        eta / 2 := by
    simpa [Real.dist_eq] using hupper_epsilon
  have hupper_lt :
      (∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon < eta := by
    have hle :
        ((∑ i ∈ Finset.range N, localError epsilon i) +
          tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2 ≤
          |((∑ i ∈ Finset.range N, localError epsilon i) +
            tailError N epsilon + eta / 2 + complementError epsilon) - eta / 2| :=
      le_abs_self _
    linarith
  exact lt_of_le_of_lt hbound_epsilon hupper_lt

/-- A real bounded test cannot carry more mass on a retained complement than
its uniform bound times the actual nonnegative scalar complement mass.  This
is the scalar-to-observable step needed in a posterior-law proof: it does
not replace a vector/test remainder by scalar convergence, but derives the
former from the latter using the literal density and measure. -/
theorem norm_setIntegral_test_mul_le_scalarComplement
    {X : Type*} [MeasurableSpace X] (mu : MeasureTheory.Measure X)
    (region : Set X) (test density : X → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hdensity_integrable : MeasureTheory.IntegrableOn density region mu) :
    ‖∫ x in region, test x * density x ∂mu‖ ≤
      bound * ∫ x in region, density x ∂mu := by
  let restricted := mu.restrict region
  have hintegrable : MeasureTheory.Integrable (fun x => bound * density x) restricted :=
    hdensity_integrable.const_mul bound
  have hnorm : ∀ᵐ x ∂restricted, ‖test x * density x‖ ≤ bound * density x := by
    filter_upwards with x
    calc
      ‖test x * density x‖ = ‖test x‖ * ‖density x‖ := norm_mul _ _
      _ = ‖test x‖ * density x := by
        rw [Real.norm_of_nonneg (hdensity_nonneg x)]
      _ ≤ bound * density x :=
        mul_le_mul_of_nonneg_right (hbound x) (hdensity_nonneg x)
  change ‖∫ x, test x * density x ∂restricted‖ ≤
    bound * ∫ x, density x ∂restricted
  calc
    ‖∫ x, test x * density x ∂restricted‖ ≤
        ∫ x, bound * density x ∂restricted :=
      MeasureTheory.norm_integral_le_of_norm_le hintegrable hnorm
    _ = bound * ∫ x, density x ∂restricted :=
      MeasureTheory.integral_const_mul bound density

/-- Uniformly bounded tests inherit vanishing actual complement mass from a
scalar complement theorem.  The regions may move with the refresh scale; the
only analytic assumptions are real nonnegative density and integrability on
those literal regions. -/
theorem setIntegral_test_mul_tendsto_zero_of_scalarComplement
    {X : Type*} [MeasurableSpace X] (mu : MeasureTheory.Measure X)
    (region : ℝ → Set X) (test : X → ℝ) (density : ℝ → X → ℝ)
    (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (hdensity_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ x,
      0 ≤ density epsilon x)
    (hdensity_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      MeasureTheory.IntegrableOn (density epsilon) (region epsilon) mu)
    (hscalar : Tendsto (fun epsilon : ℝ =>
      ∫ x in region epsilon, density epsilon x ∂mu) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in region epsilon, test x * density epsilon x ∂mu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun epsilon => norm_nonneg _)
    ?_ (by simpa using hscalar.const_mul bound)
  filter_upwards [hdensity_nonneg, hdensity_integrable] with epsilon hnonneg hintegrable
  exact norm_setIntegral_test_mul_le_scalarComplement mu (region epsilon) test
    (density epsilon) bound hbound hnonneg hintegrable

/-- Banach-valued form of the scalar-to-observable complement bound.  The
posterior density is still real and nonnegative; a vector-valued observable
enters only through its norm.  Thus this is a genuine Bochner-integral
transfer, not a scalar proxy for a vector posterior statement. -/
theorem norm_setIntegral_smul_test_le_scalarComplement
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : MeasureTheory.Measure X) (region : Set X) (test : X → E)
    (density : X → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (hdensity_nonneg : ∀ x, 0 ≤ density x)
    (hdensity_integrable : MeasureTheory.IntegrableOn density region mu) :
    ‖∫ x in region, density x • test x ∂mu‖ ≤
      bound * ∫ x in region, density x ∂mu := by
  let restricted := mu.restrict region
  have hintegrable : MeasureTheory.Integrable (fun x => bound * density x) restricted :=
    hdensity_integrable.const_mul bound
  have hnorm : ∀ᵐ x ∂restricted, ‖density x • test x‖ ≤ bound * density x := by
    filter_upwards with x
    calc
      ‖density x • test x‖ = ‖density x‖ * ‖test x‖ := norm_smul _ _
      _ = density x * ‖test x‖ := by
        rw [Real.norm_of_nonneg (hdensity_nonneg x)]
      _ ≤ density x * bound :=
        mul_le_mul_of_nonneg_left (hbound x) (hdensity_nonneg x)
      _ = bound * density x := mul_comm _ _
  change ‖∫ x, density x • test x ∂restricted‖ ≤
    bound * ∫ x, density x ∂restricted
  calc
    ‖∫ x, density x • test x ∂restricted‖ ≤
        ∫ x, bound * density x ∂restricted :=
      MeasureTheory.norm_integral_le_of_norm_le hintegrable hnorm
    _ = bound * ∫ x, density x ∂restricted :=
      MeasureTheory.integral_const_mul bound density

/-- Moving-region Banach-observable transfer from actual scalar complement
decay.  This is the correct form for the optional Banach consequence of P1:
it still requires the scalar complement to have been proved for the true
posterior density. -/
theorem setIntegral_smul_test_tendsto_zero_of_scalarComplement
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : MeasureTheory.Measure X) (region : ℝ → Set X) (test : X → E)
    (density : ℝ → X → ℝ) (bound : ℝ)
    (hbound : ∀ x, ‖test x‖ ≤ bound)
    (hdensity_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ x,
      0 ≤ density epsilon x)
    (hdensity_integrable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      MeasureTheory.IntegrableOn (density epsilon) (region epsilon) mu)
    (hscalar : Tendsto (fun epsilon : ℝ =>
      ∫ x in region epsilon, density epsilon x ∂mu) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in region epsilon, density epsilon x • test x ∂mu)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun epsilon => norm_nonneg _)
    ?_ (by simpa using hscalar.const_mul bound)
  filter_upwards [hdensity_nonneg, hdensity_integrable] with epsilon hnonneg hintegrable
  exact norm_setIntegral_smul_test_le_scalarComplement mu (region epsilon) test
    (density epsilon) bound hbound hnonneg hintegrable

/-- The full rescaled denominator is calibrated separately from the
countable numerator argument.  This prevents a test-weighted chart series
from silently being normalized by a selected or local denominator. -/
theorem actualNormalizedObservable_tendsto
    (numerator denominator : ℝ → ℝ) (numeratorLimit denominatorLimit : ℝ)
    (hnumerator : Tendsto numerator (𝓝[>] (0 : ℝ)) (𝓝 numeratorLimit))
    (hdenominator : Tendsto denominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / denominator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit / denominatorLimit)) := by
  exact hnumerator.div hdenominator hdenominator_ne

/-- Normalization of a Banach-valued posterior numerator by a calibrated
real denominator.  The quotient is written as scalar multiplication so that
the statement does not pretend a Banach space has a field division. -/
theorem actualNormalizedBanachObservable_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (numerator : ℝ → E) (denominator : ℝ → ℝ)
    (numeratorLimit : E) (denominatorLimit : ℝ)
    (hnumerator : Tendsto numerator (𝓝[>] (0 : ℝ)) (𝓝 numeratorLimit))
    (hdenominator : Tendsto denominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => (denominator epsilon)⁻¹ • numerator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 ((denominatorLimit)⁻¹ • numeratorLimit)) := by
  exact (hdenominator.inv₀ hdenominator_ne).smul hnumerator

/-- A quantitative version of the final quotient step.  It exposes the
conditioning penalty of posterior normalization: provided the actual
denominator stays above half of its calibrated limit, a numerator error and
a denominator error propagate with explicit factors.  This is the estimate
to which a future fixed/adaptive two-scale remainder must be supplied; it is
not a claim that those errors are already available for an arbitrary fibre. -/
theorem normalizedObservable_error_bound
    (numerator numeratorLimit denominator denominatorLimit numeratorError denominatorError : ℝ)
    (hdenominatorLimit : 0 < denominatorLimit)
    (hdenominatorLower : denominatorLimit / 2 ≤ denominator)
    (hnumeratorError : |numerator - numeratorLimit| ≤ numeratorError)
    (hdenominatorError : |denominator - denominatorLimit| ≤ denominatorError) :
    |numerator / denominator - numeratorLimit / denominatorLimit| ≤
      (2 / denominatorLimit) * numeratorError +
        (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError := by
  have hdenominator : 0 < denominator := by
    have hhalf : 0 < denominatorLimit / 2 := by positivity
    exact lt_of_lt_of_le hhalf hdenominatorLower
  have hnumerr_nonneg : 0 ≤ numeratorError :=
    (abs_nonneg (numerator - numeratorLimit)).trans hnumeratorError
  have hdenerr_nonneg : 0 ≤ denominatorError :=
    (abs_nonneg (denominator - denominatorLimit)).trans hdenominatorError
  have hsplit :
      numerator / denominator - numeratorLimit / denominatorLimit =
        (numerator - numeratorLimit) / denominator +
          numeratorLimit * (denominatorLimit - denominator) /
            (denominator * denominatorLimit) := by
    field_simp [ne_of_gt hdenominator, ne_of_gt hdenominatorLimit]
    ring
  have hfirst : |(numerator - numeratorLimit) / denominator| ≤
      (2 / denominatorLimit) * numeratorError := by
    calc
      |(numerator - numeratorLimit) / denominator| =
          |numerator - numeratorLimit| / denominator := by
            rw [abs_div, abs_of_pos hdenominator]
      _ ≤ numeratorError / denominator :=
        div_le_div_of_nonneg_right hnumeratorError hdenominator.le
      _ ≤ numeratorError / (denominatorLimit / 2) :=
        div_le_div_of_nonneg_left hnumerr_nonneg (by positivity) hdenominatorLower
      _ = (2 / denominatorLimit) * numeratorError := by
        field_simp [ne_of_gt hdenominatorLimit]
  have hproduct_lower : denominatorLimit / 2 * denominatorLimit ≤
      denominator * denominatorLimit :=
    mul_le_mul_of_nonneg_right hdenominatorLower hdenominatorLimit.le
  have hsecond : |numeratorLimit * (denominatorLimit - denominator) /
      (denominator * denominatorLimit)| ≤
      (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError := by
    calc
      |numeratorLimit * (denominatorLimit - denominator) /
          (denominator * denominatorLimit)| =
          (|numeratorLimit| * |denominator - denominatorLimit|) /
            (denominator * denominatorLimit) := by
            rw [abs_div, abs_mul, abs_sub_comm]
            rw [abs_of_pos (mul_pos hdenominator hdenominatorLimit)]
      _ ≤ (|numeratorLimit| * denominatorError) /
            (denominator * denominatorLimit) := by
            gcongr
      _ ≤ (|numeratorLimit| * denominatorError) /
            (denominatorLimit / 2 * denominatorLimit) := by
            apply div_le_div_of_nonneg_left
            · exact mul_nonneg (abs_nonneg _) hdenerr_nonneg
            · positivity
            · exact hproduct_lower
      _ = (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError := by
        field_simp [ne_of_gt hdenominatorLimit]
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hfirst hsecond)

/-- Eventual form of `normalizedObservable_error_bound`.  This is the
small-noise quotient gate used by P1/O2: once the actual denominator has an
eventual calibrated floor and the numerator/denominator errors are available
eventually, the normalized posterior observable has an eventual explicit
error bound. -/
theorem normalizedObservable_error_bound_eventually
    (numerator denominator : ℝ → ℝ)
    (numeratorLimit denominatorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    (hdenominatorLimit : 0 < denominatorLimit)
    (hdenominatorLower : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      denominatorLimit / 2 ≤ denominator epsilon)
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |denominator epsilon - denominatorLimit| ≤ denominatorError epsilon) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon / denominator epsilon - numeratorLimit / denominatorLimit| ≤
        (2 / denominatorLimit) * numeratorError epsilon +
          (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError epsilon := by
  filter_upwards [hdenominatorLower, hnumeratorError, hdenominatorError] with
    epsilon hfloor hnumerr hdenerr
  exact normalizedObservable_error_bound
    (numerator epsilon) numeratorLimit (denominator epsilon) denominatorLimit
    (numeratorError epsilon) (denominatorError epsilon)
    hdenominatorLimit hfloor hnumerr hdenerr

/-- Error-bound-to-convergence form of the normalized observable gate.  This
is the form used when geometry supplies quantitative numerator and
denominator remainders rather than direct convergence of the raw quotient. -/
theorem normalizedObservable_tendsto_of_eventual_error_bounds
    (numerator denominator : ℝ → ℝ)
    (numeratorLimit denominatorLimit : ℝ)
    (numeratorError denominatorError : ℝ → ℝ)
    (hdenominatorLimit : 0 < denominatorLimit)
    (hdenominatorLower : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      denominatorLimit / 2 ≤ denominator epsilon)
    (hnumeratorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numerator epsilon - numeratorLimit| ≤ numeratorError epsilon)
    (hdenominatorError : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |denominator epsilon - denominatorLimit| ≤ denominatorError epsilon)
    (hnumeratorError_tendsto :
      Tendsto numeratorError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominatorError_tendsto :
      Tendsto denominatorError (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / denominator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit / denominatorLimit)) := by
  have hbound :=
    normalizedObservable_error_bound_eventually numerator denominator
      numeratorLimit denominatorLimit numeratorError denominatorError
      hdenominatorLimit hdenominatorLower hnumeratorError hdenominatorError
  have hupper : Tendsto
      (fun epsilon : ℝ =>
        (2 / denominatorLimit) * numeratorError epsilon +
          (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnum :
        Tendsto (fun epsilon : ℝ => (2 / denominatorLimit) * numeratorError epsilon)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hnumeratorError_tendsto.const_mul (2 / denominatorLimit)
    have hden :
        Tendsto
          (fun epsilon : ℝ =>
            (2 * |numeratorLimit| / denominatorLimit ^ 2) * denominatorError epsilon)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hdenominatorError_tendsto.const_mul
        (2 * |numeratorLimit| / denominatorLimit ^ 2)
    simpa using hnum.add hden
  have hdiff : Tendsto
      (fun epsilon : ℝ =>
        numerator epsilon / denominator epsilon - numeratorLimit / denominatorLimit)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero'
      (Filter.Eventually.of_forall fun epsilon => norm_nonneg _)
      ?_ hupper
    filter_upwards [hbound] with epsilon hbound_epsilon
    simpa [Real.norm_eq_abs] using hbound_epsilon
  have hsum : Tendsto
      (fun epsilon : ℝ =>
        (numerator epsilon / denominator epsilon - numeratorLimit / denominatorLimit) +
          numeratorLimit / denominatorLimit)
      (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit / denominatorLimit)) := by
    have hconst : Tendsto
        (fun _epsilon : ℝ => numeratorLimit / denominatorLimit)
        (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit / denominatorLimit)) :=
      tendsto_const_nhds
    simpa using hdiff.add hconst
  apply hsum.congr'
  filter_upwards with epsilon
  ring

/-- **Full posterior observable assembly.**  This composes the countable
actual-numerator theorem with an independently calibrated denominator.  A
bounded test has to enter through a real `chart` contribution and the real
complement; neither its tail nor its normalization is manufactured here. -/
theorem actualCountablePosteriorObservable_tendsto
    (fullNumerator numeratorComplement : ℝ → ℝ) (chartNumerator : ℝ → ℕ → ℝ)
    (chartNumeratorLimit numeratorMajorant : ℕ → ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hchartNumerator : ∀ i, Tendsto (fun epsilon : ℝ => chartNumerator epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit i)))
    (hnumeratorDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chartNumerator epsilon i‖ ≤ numeratorMajorant i)
    (hnumeratorComplement : Tendsto numeratorComplement (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hnumeratorReassembly : ActualCountableReassembly
      fullNumerator numeratorComplement chartNumerator)
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => fullNumerator epsilon / fullDenominator epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' i : ℕ, chartNumeratorLimit i) / denominatorLimit)) := by
  apply actualNormalizedObservable_tendsto
    fullNumerator fullDenominator (∑' i : ℕ, chartNumeratorLimit i) denominatorLimit
  · exact actualCountableNumerator_tendsto fullNumerator numeratorComplement
      chartNumerator chartNumeratorLimit numeratorMajorant hnumeratorMajorant
      hchartNumerator hnumeratorDom hnumeratorComplement hnumeratorReassembly
  · exact hdenominator
  · exact hdenominator_ne

/-- Banach-valued posterior-observable assembly.  The numerator is a true
Banach-valued actual posterior numerator, while the denominator remains the
separately calibrated scalar evidence.  This is the law-level analogue of
`actualCountablePosteriorObservable_tendsto`; it prevents a vector observable
from being normalized by a selected or proxy denominator. -/
theorem actualCountableBanachPosteriorObservable_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (fullNumerator numeratorComplement : ℝ → E)
    (chartNumerator : ℝ → ℕ → E)
    (chartNumeratorLimit : ℕ → E) (numeratorMajorant : ℕ → ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hchartNumerator : ∀ i, Tendsto (fun epsilon : ℝ => chartNumerator epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (chartNumeratorLimit i)))
    (hnumeratorDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      ‖chartNumerator epsilon i‖ ≤ numeratorMajorant i)
    (hnumeratorComplement : Tendsto numeratorComplement (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hnumeratorReassembly : ActualCountableBanachReassembly
      fullNumerator numeratorComplement chartNumerator)
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ =>
        (fullDenominator epsilon)⁻¹ • fullNumerator epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((denominatorLimit)⁻¹ • (∑' i : ℕ, chartNumeratorLimit i))) := by
  apply actualNormalizedBanachObservable_tendsto
    fullNumerator fullDenominator (∑' i : ℕ, chartNumeratorLimit i)
    denominatorLimit
  · exact actualCountableBanachNumerator_tendsto fullNumerator numeratorComplement
      chartNumerator chartNumeratorLimit numeratorMajorant hnumeratorMajorant
      hchartNumerator hnumeratorDom hnumeratorComplement hnumeratorReassembly
  · exact hdenominator
  · exact hdenominator_ne

/-- Banach-valued posterior-observable convergence through the preferred O2
head/tail/complement error interface.  This is the quotient-level companion
to `actualCountableBanachNumerator_tendsto_of_head_tail_errors_majorant`. -/
theorem actualCountableBanachPosteriorObservable_tendsto_of_head_tail_errors_majorant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (fullNumerator numeratorComplement : ℝ → E)
    (chartNumerator : ℝ → ℕ → E)
    (chartNumeratorLimit : ℕ → E) (numeratorMajorant : ℕ → ℝ)
    (localError : ℝ → ℕ → ℝ) (tailError : ℕ → ℝ → ℝ)
    (complementError : ℝ → ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chartNumerator epsilon))
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hnumeratorMajorant_nonneg : ∀ i, 0 ≤ numeratorMajorant i)
    (hlimit_le : ∀ i, ‖chartNumeratorLimit i‖ ≤ numeratorMajorant i)
    (hnumeratorReassembly : ActualCountableBanachReassembly
      fullNumerator numeratorComplement chartNumerator)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ Finset.range N,
        ‖chartNumerator epsilon i - chartNumeratorLimit i‖ ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖∑' i : ℕ, chartNumerator epsilon (i + N)‖ ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ‖numeratorComplement epsilon‖ ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ =>
        (fullDenominator epsilon)⁻¹ • fullNumerator epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((denominatorLimit)⁻¹ • (∑' i : ℕ, chartNumeratorLimit i))) := by
  apply actualNormalizedBanachObservable_tendsto
    fullNumerator fullDenominator (∑' i : ℕ, chartNumeratorLimit i)
    denominatorLimit
  · exact actualCountableBanachNumerator_tendsto_of_head_tail_errors_majorant
      fullNumerator numeratorComplement chartNumerator chartNumeratorLimit
      numeratorMajorant localError tailError complementError hchartSummable
      hnumeratorMajorant hnumeratorMajorant_nonneg hlimit_le
      hnumeratorReassembly hlocal htail hcomplement hlocalError_tendsto
      htailError_tendsto hcomplementError_tendsto
  · exact hdenominator
  · exact hdenominator_ne

/-- Posterior-observable convergence through the preferred O2
head/tail/complement error interface.  This is the quotient-level companion
to `actualCountableNumerator_tendsto_of_head_tail_errors_majorant`: once
geometry supplies the genuine actual numerator errors and an independent
denominator calibration, the normalized actual posterior observable
converges.  No dominated chart-series theorem or selected-core
normalization is invoked at this final step. -/
theorem actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant
    (fullNumerator numeratorComplement : ℝ → ℝ)
    (chartNumerator : ℝ → ℕ → ℝ)
    (chartNumeratorLimit numeratorMajorant : ℕ → ℝ)
    (localError : ℝ → ℕ → ℝ) (tailError : ℕ → ℝ → ℝ)
    (complementError : ℝ → ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hchartSummable : ∀ epsilon : ℝ, Summable (chartNumerator epsilon))
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hnumeratorMajorant_nonneg : ∀ i, 0 ≤ numeratorMajorant i)
    (hlimit_le : ∀ i, |chartNumeratorLimit i| ≤ numeratorMajorant i)
    (hnumeratorReassembly : ActualCountableReassembly
      fullNumerator numeratorComplement chartNumerator)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ Finset.range N,
        |chartNumerator epsilon i - chartNumeratorLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartNumerator epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numeratorComplement epsilon| ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => fullNumerator epsilon / fullDenominator epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' i : ℕ, chartNumeratorLimit i) / denominatorLimit)) := by
  apply actualNormalizedObservable_tendsto
    fullNumerator fullDenominator (∑' i : ℕ, chartNumeratorLimit i)
    denominatorLimit
  · exact actualCountableNumerator_tendsto_of_head_tail_errors_majorant
      fullNumerator numeratorComplement chartNumerator chartNumeratorLimit
      numeratorMajorant localError tailError complementError hchartSummable
      hnumeratorMajorant hnumeratorMajorant_nonneg hlimit_le
      hnumeratorReassembly hlocal htail hcomplement hlocalError_tendsto
      htailError_tendsto hcomplementError_tendsto
  · exact hdenominator
  · exact hdenominator_ne

/-- Quotient-level posterior-observable convergence through the O2
head/tail/complement error interface, with eventual small-noise chart
summability.  This is the scalar observable closure matching
`actualCountableNumerator_tendsto_of_head_tail_errors_majorant_eventuallySummable` and does
not require a globally quantified chart-summability assumption. -/
theorem actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant_eventuallySummable
    (fullNumerator numeratorComplement : ℝ → ℝ)
    (chartNumerator : ℝ → ℕ → ℝ)
    (chartNumeratorLimit numeratorMajorant : ℕ → ℝ)
    (localError : ℝ → ℕ → ℝ) (tailError : ℕ → ℝ → ℝ)
    (complementError : ℝ → ℝ)
    (fullDenominator : ℝ → ℝ) (denominatorLimit : ℝ)
    (hchartSummable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), Summable (chartNumerator epsilon))
    (hnumeratorMajorant : Summable numeratorMajorant)
    (hnumeratorMajorant_nonneg : ∀ i, 0 ≤ numeratorMajorant i)
    (hlimit_le : ∀ i, |chartNumeratorLimit i| ≤ numeratorMajorant i)
    (hnumeratorReassembly : ActualCountableReassembly
      fullNumerator numeratorComplement chartNumerator)
    (hlocal : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ Finset.range N,
        |chartNumerator epsilon i - chartNumeratorLimit i| ≤ localError epsilon i)
    (htail : ∀ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |∑' i : ℕ, chartNumerator epsilon (i + N)| ≤ tailError N epsilon)
    (hcomplement : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |numeratorComplement epsilon| ≤ complementError epsilon)
    (hlocalError_tendsto : ∀ i : ℕ,
      Tendsto (fun epsilon : ℝ => localError epsilon i) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htailError_tendsto : ∀ N : ℕ,
      Tendsto (tailError N) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcomplementError_tendsto :
      Tendsto complementError (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenominator : Tendsto fullDenominator (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (hdenominator_ne : denominatorLimit ≠ 0) :
    Tendsto (fun epsilon : ℝ => fullNumerator epsilon / fullDenominator epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' i : ℕ, chartNumeratorLimit i) / denominatorLimit)) := by
  apply actualNormalizedObservable_tendsto
    fullNumerator fullDenominator (∑' i : ℕ, chartNumeratorLimit i)
    denominatorLimit
  · exact actualCountableNumerator_tendsto_of_head_tail_errors_majorant_eventuallySummable
      fullNumerator numeratorComplement chartNumerator chartNumeratorLimit
      numeratorMajorant localError tailError complementError hchartSummable
      hnumeratorMajorant hnumeratorMajorant_nonneg hlimit_le
      hnumeratorReassembly hlocal htail hcomplement hlocalError_tendsto
      htailError_tendsto hcomplementError_tendsto
  · exact hdenominator
  · exact hdenominator_ne

end

end VPSP.P1ActualPosteriorAssembly

#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableNumerator_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachNumerator_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTailReassembly
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTailReassembly_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachHeadTailReassembly
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachHeadTailReassembly_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_error_bound_eventually
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_error_bound_eventually_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.limitTail_abs_le_majorant_tail
#print axioms VPSP.P1ActualPosteriorAssembly.limitTail_norm_le_majorant_tail
#print axioms VPSP.P1ActualPosteriorAssembly.tendsto_majorant_tail_zero
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.exists_head_actualCountableHeadTail_tsum_error_bound_eventually_of_limit_majorant_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableNumerator_tendsto_of_head_tail_errors_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableNumerator_tendsto_of_head_tail_errors_majorant_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant_eventuallySummable
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.exists_head_actualCountableBanachHeadTail_tsum_error_bound_eventually_of_limit_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachNumerator_tendsto_of_head_tail_errors_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.norm_setIntegral_test_mul_le_scalarComplement
#print axioms VPSP.P1ActualPosteriorAssembly.setIntegral_test_mul_tendsto_zero_of_scalarComplement
#print axioms VPSP.P1ActualPosteriorAssembly.norm_setIntegral_smul_test_le_scalarComplement
#print axioms VPSP.P1ActualPosteriorAssembly.setIntegral_smul_test_tendsto_zero_of_scalarComplement
#print axioms VPSP.P1ActualPosteriorAssembly.actualNormalizedObservable_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.actualNormalizedBanachObservable_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.normalizedObservable_error_bound
#print axioms VPSP.P1ActualPosteriorAssembly.normalizedObservable_error_bound_eventually
#print axioms VPSP.P1ActualPosteriorAssembly.normalizedObservable_tendsto_of_eventual_error_bounds
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountablePosteriorObservable_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachPosteriorObservable_tendsto
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountableBanachPosteriorObservable_tendsto_of_head_tail_errors_majorant
#print axioms VPSP.P1ActualPosteriorAssembly.actualCountablePosteriorObservable_tendsto_of_head_tail_errors_majorant
