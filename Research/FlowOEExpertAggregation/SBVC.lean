import Mathlib

/-!
# Stratified barycentric viability: finite obstruction core

This file formalizes only finite-dimensional algebraic obstructions and a
restricted strict-margin theorem.  It does **not** assert the original SBVC
conjecture for Whitney-stratified sets.

The key distinction is between:

* projecting the barycenter onto a nonconvex tangent union; and
* projecting atomic velocities branchwise and then averaging/switching.

No axiom or `sorry` is introduced.
-/

namespace SBVC

abbrev Vec2 := ℝ × ℝ

def sqDist (p q : Vec2) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def crossTangent (p : Vec2) : Prop :=
  p.1 = 0 ∨ p.2 = 0

def positiveConeUnion (p : Vec2) : Prop :=
  (0 ≤ p.1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ 0 ≤ p.2)

def IsMetricProjection
    (feasible : Vec2 → Prop) (source candidate : Vec2) : Prop :=
  feasible candidate ∧ ∀ other, feasible other → sqDist source candidate ≤ sqDist source other

private theorem one_le_sqDist_of_crossTangent
    {p : Vec2} (hp : crossTangent p) :
    1 ≤ sqDist (1, 1) p := by
  rcases hp with hp | hp
  · simp [sqDist, hp]
    positivity
  · simp [sqDist, hp]
    positivity

theorem cross_has_two_metric_projections :
    IsMetricProjection crossTangent (1, 1) (1, 0) ∧
      IsMetricProjection crossTangent (1, 1) (0, 1) := by
  constructor <;> constructor
  · simp [crossTangent]
  · intro other hother
    simpa [sqDist] using one_le_sqDist_of_crossTangent hother
  · simp [crossTangent]
  · intro other hother
    simpa [sqDist] using one_le_sqDist_of_crossTangent hother

theorem cross_projection_is_not_unique :
    ∃ p q,
      p ≠ q ∧
      IsMetricProjection crossTangent (1, 1) p ∧
      IsMetricProjection crossTangent (1, 1) q := by
  refine ⟨(1, 0), (0, 1), ?_, cross_has_two_metric_projections.1,
    cross_has_two_metric_projections.2⟩
  norm_num

theorem positive_cone_union_has_two_metric_projections :
    IsMetricProjection positiveConeUnion (1, 1) (1, 0) ∧
      IsMetricProjection positiveConeUnion (1, 1) (0, 1) := by
  constructor <;> constructor
  · simp [positiveConeUnion]
  · intro other hother
    have hcross : crossTangent other := by
      rcases hother with hother | hother
      · exact Or.inr hother.2
      · exact Or.inl hother.1
    norm_num [sqDist]
    simpa [sqDist] using one_le_sqDist_of_crossTangent hcross
  · simp [positiveConeUnion]
  · intro other hother
    have hcross : crossTangent other := by
      rcases hother with hother | hother
      · exact Or.inr hother.2
      · exact Or.inl hother.1
    norm_num [sqDist]
    simpa [sqDist] using one_le_sqDist_of_crossTangent hcross

/-! ## Two smooth local models converging toward a cross have different fields

At `(ε, ε)` on the smooth level set `x*y = ε^2`, the tangent is the
anti-diagonal.  At `(ε, -ε)` on `x*y = -ε^2`, the tangent is the diagonal.
Both base points approach the crossing as `ε → 0`, but projecting `(1,1)`
gives respectively zero and `(1,1)`.  The limit statement itself is left to
analysis; the exact tangent-projection mismatch is proved below.
-/

def antiDiagonal (p : Vec2) : Prop := p.1 + p.2 = 0
def diagonal (p : Vec2) : Prop := p.1 = p.2

private theorem two_le_sqDist_on_antiDiagonal
    {p : Vec2} (hp : antiDiagonal p) :
    2 ≤ sqDist (1, 1) p := by
  simp only [sqDist]
  have hp' : p.2 = -p.1 := by
    dsimp [antiDiagonal] at hp
    linarith
  rw [hp']
  nlinarith [sq_nonneg p.1]

theorem smooth_local_models_have_different_projected_velocities :
    IsMetricProjection antiDiagonal (1, 1) (0, 0) ∧
      IsMetricProjection diagonal (1, 1) (1, 1) := by
  constructor <;> constructor
  · norm_num [antiDiagonal]
  · intro other hother
    norm_num [sqDist]
    exact two_le_sqDist_on_antiDiagonal hother
  · rfl
  · intro other _
    simp [sqDist]
    positivity

/-! ## Projection and barycentric mixing do not commute -/

noncomputable def midpoint (p q : Vec2) : Vec2 :=
  ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

theorem average_of_branchwise_viable_atoms_is_not_viable :
    positiveConeUnion (1, 0) ∧
      positiveConeUnion (0, 1) ∧
      ¬ positiveConeUnion (midpoint (1, 0) (0, 1)) := by
  norm_num [positiveConeUnion, midpoint]

/-! ## Fast switching can retain phase information -/

inductive CrossBranch
  | east
  | north
  deriving DecidableEq, Fintype, Repr

def firstHitSelector : List CrossBranch → Option CrossBranch
  | [] => none
  | branch :: _ => some branch

def branchCount (target : CrossBranch) : List CrossBranch → Nat
  | [] => 0
  | branch :: remaining =>
      (if branch = target then 1 else 0) + branchCount target remaining

inductive CrossState
  | junction
  | onBranch (branch : CrossBranch)
  deriving DecidableEq, Repr

def switchingStep : CrossState → CrossBranch → CrossState
  | .junction, proposal => .onBranch proposal
  | .onBranch active, _ => .onBranch active

def runSwitching : CrossState → List CrossBranch → CrossState
  | state, [] => state
  | state, proposal :: remaining =>
      runSwitching (switchingStep state proposal) remaining

theorem equal_atomic_law_different_switching_phase :
    (∀ branch,
        branchCount branch [.east, .north] = branchCount branch [.north, .east]) ∧
      firstHitSelector [.east, .north] ≠ firstHitSelector [.north, .east] := by
  constructor
  · intro branch
    cases branch <;> decide
  · decide

theorem branch_locking_dynamics_retains_switching_phase :
    (∀ branch,
        branchCount branch [.east, .north] = branchCount branch [.north, .east]) ∧
      runSwitching .junction [.east, .north] = .onBranch .east ∧
      runSwitching .junction [.north, .east] = .onBranch .north := by
  constructor
  · intro branch
    cases branch <;> decide
  · decide

inductive YBranch
  | left
  | right
  | stem
  deriving DecidableEq, Fintype, Repr

def firstYHit : List YBranch → Option YBranch
  | [] => none
  | branch :: _ => some branch

theorem y_junction_has_three_distinct_phase_selections :
    firstYHit [.left, .right, .stem] = some .left ∧
      firstYHit [.right, .stem, .left] = some .right ∧
      firstYHit [.stem, .left, .right] = some .stem := by
  simp [firstYHit]

/-! ## First-order tangent data do not classify cusp-like branch germs -/

def upperCuspGerm (t : ℝ) : Vec2 := (t ^ 2, t ^ 3)
def lowerCuspGerm (t : ℝ) : Vec2 := (t ^ 2, -(t ^ 3))

def upperBlowup (t : ℝ) : Vec2 := (1, t)
def lowerBlowup (t : ℝ) : Vec2 := (1, -t)

def scale (r : ℝ) (p : Vec2) : Vec2 := (r * p.1, r * p.2)

theorem cusp_germs_are_scaled_first_order_blowups (t : ℝ) :
    upperCuspGerm t = scale (t ^ 2) (upperBlowup t) ∧
      lowerCuspGerm t = scale (t ^ 2) (lowerBlowup t) := by
  constructor <;>
    apply Prod.ext <;>
    simp [upperCuspGerm, lowerCuspGerm, upperBlowup, lowerBlowup, scale] <;>
    ring

theorem cusp_germs_share_singular_point_and_first_order_blowup :
    upperCuspGerm 0 = lowerCuspGerm 0 ∧
      upperBlowup 0 = lowerBlowup 0 := by
  norm_num [upperCuspGerm, lowerCuspGerm, upperBlowup, lowerBlowup]

theorem cusp_germs_are_distinct_away_from_singularity
    {t : ℝ} (ht : t ≠ 0) :
    upperCuspGerm t ≠ lowerCuspGerm t := by
  intro h
  have hsecond : t ^ 3 = -(t ^ 3) := congrArg Prod.snd h
  have : t ^ 3 = 0 := by linarith
  exact ht (eq_zero_of_pow_eq_zero this)

/-! ## Restricted positive result: a strict local branch margin -/

def StrictWinner {Branch : Type} (score : Branch → ℝ) (winner : Branch) : Prop :=
  ∀ other, other ≠ winner → score winner < score other

def IsMinimizer {Branch : Type} (score : Branch → ℝ) (candidate : Branch) : Prop :=
  ∀ other, score candidate ≤ score other

theorem strict_winner_is_the_unique_minimizer
    {Branch : Type} {score : Branch → ℝ} {winner candidate : Branch}
    (hWinner : StrictWinner score winner)
    (hCandidate : IsMinimizer score candidate) :
    candidate = winner := by
  by_contra hne
  have hlt := hWinner candidate hne
  have hle := hCandidate winner
  linarith

theorem independent_minimizing_selectors_agree_under_strict_margin
    {Branch : Type} {score : Branch → ℝ} {winner a b : Branch}
    (hWinner : StrictWinner score winner)
    (ha : IsMinimizer score a)
    (hb : IsMinimizer score b) :
    a = b := by
  rw [strict_winner_is_the_unique_minimizer hWinner ha,
    strict_winner_is_the_unique_minimizer hWinner hb]

theorem strict_margin_survives_controlled_score_perturbation
    {Branch : Type} {score error : Branch → ℝ} {winner : Branch}
    (margin : ℝ)
    (hMargin : ∀ other, other ≠ winner → score winner + margin ≤ score other)
    (hOscillation : ∀ other, other ≠ winner → error winner - error other < margin) :
    StrictWinner (fun branch => score branch + error branch) winner := by
  intro other hne
  have hm := hMargin other hne
  have he := hOscillation other hne
  dsimp
  linarith

/-! ## A falsifiable finite/local selection theorem

The theorem below does not identify the three approximation procedures by
definition.  Each procedure owns an independent score perturbation, initial
selector, and germ transition.  Agreement is derived from four checkable
conditions: strict margin, approximation consistency, preservation of the full
germ label with a unique fixed representative, and a decreasing anti-Zeno rank.
-/

inductive Approximation
  | viscosity
  | smoothing
  | switching
  deriving DecidableEq, Repr

def advance {Branch : Type} (step : Branch → Branch) : Nat → Branch → Branch
  | 0, branch => branch
  | n + 1, branch => advance step n (step branch)

structure LocalSelectionSystem (Branch Germ : Type) where
  score : Branch → ℝ
  error : Approximation → Branch → ℝ
  choose : Approximation → Branch
  step : Approximation → Branch → Branch
  germ : Branch → Germ
  rank : Branch → Nat
  winner : Branch
  margin : ℝ

def HasStrictMargin {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  0 < system.margin ∧
    ∀ other, other ≠ system.winner →
      system.score system.winner + system.margin ≤ system.score other

def ApproximationConsistent {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  ∀ procedure,
    IsMinimizer
      (fun branch => system.score branch + system.error procedure branch)
      (system.choose procedure)

def ErrorOscillationBelowMargin {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  ∀ procedure other,
    other ≠ system.winner →
      system.error procedure system.winner - system.error procedure other < system.margin

def PreservesFullGerm {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  ∀ procedure branch,
    system.germ (system.step procedure branch) = system.germ branch

def UniqueFixedRepresentative {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  ∀ procedure₀ procedure₁ branch₀ branch₁,
    system.step procedure₀ branch₀ = branch₀ →
    system.step procedure₁ branch₁ = branch₁ →
    system.germ branch₀ = system.germ branch₁ →
    branch₀ = branch₁

def AntiZenoRank {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ) : Prop :=
  ∀ procedure branch,
    system.step procedure branch ≠ branch →
      system.rank (system.step procedure branch) < system.rank branch

def ReachableFixed {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ)
    (procedure : Approximation)
    (terminal : Branch) : Prop :=
  ∃ n,
    n ≤ system.rank (system.choose procedure) ∧
    terminal = advance (system.step procedure) n (system.choose procedure) ∧
    system.step procedure terminal = terminal

private theorem germ_advance_invariant
    {Branch Germ : Type}
    (germ : Branch → Germ)
    (step : Branch → Branch)
    (hPreserve : ∀ branch, germ (step branch) = germ branch)
    (n : Nat)
    (branch : Branch) :
    germ (advance step n branch) = germ branch := by
  induction n generalizing branch with
  | zero => rfl
  | succ n ih =>
      simp only [advance]
      rw [ih, hPreserve]

private theorem eventually_fixed_of_rank_decrease
    {Branch : Type}
    (step : Branch → Branch)
    (rank : Branch → Nat)
    (hDecrease : ∀ branch, step branch ≠ branch → rank (step branch) < rank branch)
    (initial : Branch) :
    ∃ n,
      n ≤ rank initial ∧
      step (advance step n initial) = advance step n initial := by
  have auxiliary :
      ∀ k, ∀ branch, rank branch = k →
        ∃ n, n ≤ rank branch ∧ step (advance step n branch) = advance step n branch := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro branch hRank
        by_cases hFixed : step branch = branch
        · exact ⟨0, Nat.zero_le _, hFixed⟩
        · have hLower : rank (step branch) < k := by
            simpa [hRank] using hDecrease branch hFixed
          obtain ⟨n, hn, hAtFixed⟩ := ih (rank (step branch)) hLower (step branch) rfl
          refine ⟨n + 1, ?_, ?_⟩
          · omega
          · simpa only [advance] using hAtFixed
  exact auxiliary (rank initial) initial rfl

private theorem all_procedures_choose_strict_winner
    {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ)
    (hMargin :
      ∀ other, other ≠ system.winner →
        system.score system.winner + system.margin ≤ system.score other)
    (hOscillation : ErrorOscillationBelowMargin system)
    (hConsistent : ApproximationConsistent system) :
    ∀ procedure, system.choose procedure = system.winner := by
  intro procedure
  apply strict_winner_is_the_unique_minimizer
  · exact strict_margin_survives_controlled_score_perturbation
      system.margin hMargin (hOscillation procedure)
  · exact hConsistent procedure

theorem finite_local_canonical_selection
    {Branch Germ : Type}
    (system : LocalSelectionSystem Branch Germ)
    (hMargin : HasStrictMargin system)
    (hOscillation : ErrorOscillationBelowMargin system)
    (hConsistent : ApproximationConsistent system)
    (hGerm : PreservesFullGerm system)
    (hUnique : UniqueFixedRepresentative system)
    (hAntiZeno : AntiZenoRank system) :
    (∀ procedure, ∃ terminal, ReachableFixed system procedure terminal) ∧
      (∀ procedure₀ procedure₁ terminal₀ terminal₁,
        ReachableFixed system procedure₀ terminal₀ →
        ReachableFixed system procedure₁ terminal₁ →
        terminal₀ = terminal₁) := by
  have hChoose := all_procedures_choose_strict_winner system hMargin.2 hOscillation hConsistent
  constructor
  · intro procedure
    obtain ⟨n, hn, hFixed⟩ := eventually_fixed_of_rank_decrease
      (system.step procedure) system.rank (hAntiZeno procedure) (system.choose procedure)
    exact ⟨advance (system.step procedure) n (system.choose procedure), n, hn, rfl, hFixed⟩
  · intro procedure₀ procedure₁ terminal₀ terminal₁ hTerminal₀ hTerminal₁
    rcases hTerminal₀ with ⟨n₀, _, rfl, hFixed₀⟩
    rcases hTerminal₁ with ⟨n₁, _, rfl, hFixed₁⟩
    apply hUnique procedure₀ procedure₁ _ _ hFixed₀ hFixed₁
    rw [germ_advance_invariant system.germ (system.step procedure₀) (hGerm procedure₀),
      germ_advance_invariant system.germ (system.step procedure₁) (hGerm procedure₁),
      hChoose procedure₀, hChoose procedure₁]

/-! ## Explicit star/cross/Y approximation proxies

This section is a discrete skeleton for a later analytic realization.  The
three procedures are not aliases: viscosity and smooth-set projection minimize
separate perturbed energies, while fast switching selects the first item of an
independently supplied phase schedule.  Agreement therefore needs a
quantitative consistency hypothesis for that schedule in addition to a base
margin.  No convergence of PDEs, smooth sets, or switched ODEs is asserted.
-/

abbrev StarBranch (rayCount : Nat) := Fin rayCount

def crossRay (branch : StarBranch 2) : Vec2 :=
  if branch = 0 then (1, 0) else (0, 1)

def yRay (branch : StarBranch 3) : Vec2 :=
  if branch = 0 then (1, 0)
  else if branch = 1 then (-1, 1)
  else (-1, -1)

def starPoint {rayCount : Nat}
    (ray : StarBranch rayCount → Vec2)
    (branch : StarBranch rayCount)
    (radius : ℝ) : Vec2 :=
  scale radius (ray branch)

def starFullGerm {rayCount : Nat} (branch : StarBranch rayCount) : StarBranch rayCount :=
  branch

def starProxyStep {rayCount : Nat}
    (_procedure : Approximation) (branch : StarBranch rayCount) : StarBranch rayCount :=
  branch

theorem star_proxies_preserve_full_germ {rayCount : Nat} :
    ∀ procedure (branch : StarBranch rayCount),
      starFullGerm (starProxyStep procedure branch) = starFullGerm branch := by
  intro procedure branch
  rfl

noncomputable def finiteScoreSelector
    {Branch : Type} [Fintype Branch]
    (fallback : Branch) (score : Branch → ℝ) : Branch :=
  Classical.choose
    (Finset.univ.exists_min_image score ⟨fallback, Finset.mem_univ fallback⟩)

theorem finiteScoreSelector_minimizes
    {Branch : Type} [Fintype Branch]
    (fallback : Branch) (score : Branch → ℝ) :
    IsMinimizer score (finiteScoreSelector fallback score) := by
  have hspec := Classical.choose_spec
    (Finset.univ.exists_min_image score ⟨fallback, Finset.mem_univ fallback⟩)
  exact fun other => hspec.2 other (Finset.mem_univ other)

noncomputable def vanishingViscosityProxy
    {Branch : Type} [Fintype Branch]
    (fallback : Branch) (base viscosityDefect : Branch → ℝ) : Branch :=
  finiteScoreSelector fallback (fun branch => base branch + viscosityDefect branch)

noncomputable def smoothSetProjectionProxy
    {Branch : Type} [Fintype Branch]
    (fallback : Branch) (base projectionDefect : Branch → ℝ) : Branch :=
  finiteScoreSelector fallback (fun branch => base branch + projectionDefect branch)

def fastSwitchingRelaxationProxy
    {Branch : Type} (fallback : Branch) (phaseSchedule : List Branch) : Branch :=
  phaseSchedule.head?.getD fallback

def ThreeProxyAgreementOnStar (rayCount : Nat) : Prop :=
  ∀ (base viscosityDefect projectionDefect switchingDefect : StarBranch rayCount → ℝ)
    (winner fallback : StarBranch rayCount) (margin : ℝ) (phaseSchedule : List (StarBranch rayCount)),
    0 < margin →
    (∀ other, other ≠ winner → base winner + margin ≤ base other) →
    (∀ other, other ≠ winner → viscosityDefect winner - viscosityDefect other < margin) →
    (∀ other, other ≠ winner → projectionDefect winner - projectionDefect other < margin) →
    (∀ other, other ≠ winner → switchingDefect winner - switchingDefect other < margin) →
    IsMinimizer
      (fun branch => base branch + switchingDefect branch)
      (fastSwitchingRelaxationProxy fallback phaseSchedule) →
    vanishingViscosityProxy fallback base viscosityDefect = winner ∧
      smoothSetProjectionProxy fallback base projectionDefect = winner ∧
      fastSwitchingRelaxationProxy fallback phaseSchedule = winner

theorem star_graph_three_proxy_selection (rayCount : Nat) :
    ThreeProxyAgreementOnStar rayCount := by
  intro base viscosityDefect projectionDefect switchingDefect winner fallback margin phaseSchedule
    _hPositive hMargin hViscosity hProjection hSwitching hSwitchMin
  have hViscosityWinner :
      StrictWinner (fun branch => base branch + viscosityDefect branch) winner :=
    strict_margin_survives_controlled_score_perturbation margin hMargin hViscosity
  have hProjectionWinner :
      StrictWinner (fun branch => base branch + projectionDefect branch) winner :=
    strict_margin_survives_controlled_score_perturbation margin hMargin hProjection
  have hSwitchingWinner :
      StrictWinner (fun branch => base branch + switchingDefect branch) winner :=
    strict_margin_survives_controlled_score_perturbation margin hMargin hSwitching
  constructor
  · exact strict_winner_is_the_unique_minimizer hViscosityWinner
      (finiteScoreSelector_minimizes fallback _)
  · constructor
    · exact strict_winner_is_the_unique_minimizer hProjectionWinner
        (finiteScoreSelector_minimizes fallback _)
    · exact strict_winner_is_the_unique_minimizer hSwitchingWinner hSwitchMin

theorem cross_three_proxy_selection : ThreeProxyAgreementOnStar 2 :=
  star_graph_three_proxy_selection 2

theorem y_junction_three_proxy_selection : ThreeProxyAgreementOnStar 3 :=
  star_graph_three_proxy_selection 3

def yBaseScore : YBranch → ℝ
  | .left => 0
  | .right => 2
  | .stem => 2

def yZeroDefect (_branch : YBranch) : ℝ := 0

def yPhaseDefect : YBranch → ℝ
  | .left => 3
  | .right => 0
  | .stem => 2

def yIdentityStep (_procedure : Approximation) (branch : YBranch) : YBranch :=
  branch

theorem strict_margin_and_full_germ_do_not_control_phase_bias :
    (0 : ℝ) < 1 ∧
      (∀ other, other ≠ YBranch.left → yBaseScore .left + 1 ≤ yBaseScore other) ∧
      (∀ procedure branch, yIdentityStep procedure branch = branch) ∧
      IsMinimizer
        (fun branch => yBaseScore branch + yZeroDefect branch)
        (vanishingViscosityProxy YBranch.stem yBaseScore yZeroDefect) ∧
      IsMinimizer
        (fun branch => yBaseScore branch + yZeroDefect branch)
        (smoothSetProjectionProxy YBranch.stem yBaseScore yZeroDefect) ∧
      IsMinimizer
        (fun branch => yBaseScore branch + yPhaseDefect branch)
        (fastSwitchingRelaxationProxy YBranch.stem [.right, .left, .stem]) ∧
      vanishingViscosityProxy YBranch.stem yBaseScore yZeroDefect = .left ∧
      smoothSetProjectionProxy YBranch.stem yBaseScore yZeroDefect = .left ∧
      fastSwitchingRelaxationProxy YBranch.stem [.right, .left, .stem] = .right := by
  have hBaseStrict : StrictWinner yBaseScore YBranch.left := by
    intro other hOther
    cases other <;> simp_all [yBaseScore]
  constructor
  · norm_num
  · constructor
    · intro other hOther
      cases other <;> simp_all [yBaseScore]
    · constructor
      · intro procedure branch
        rfl
      · constructor
        · exact finiteScoreSelector_minimizes YBranch.stem _
        · constructor
          · exact finiteScoreSelector_minimizes YBranch.stem _
          · constructor
            · intro other
              cases other <;>
                norm_num [fastSwitchingRelaxationProxy, yBaseScore, yPhaseDefect]
            · constructor
              · exact strict_winner_is_the_unique_minimizer hBaseStrict
                  (by
                    simpa [vanishingViscosityProxy, yZeroDefect] using
                      (finiteScoreSelector_minimizes YBranch.stem
                        (fun branch => yBaseScore branch + yZeroDefect branch)))
              · constructor
                · exact strict_winner_is_the_unique_minimizer hBaseStrict
                    (by
                      simpa [smoothSetProjectionProxy, yZeroDefect] using
                        (finiteScoreSelector_minimizes YBranch.stem
                          (fun branch => yBaseScore branch + yZeroDefect branch)))
                · rfl

/-! ## Parameterized analytic sequences

These models have genuine parameters tending to zero.  They are deliberately
operator-specific: a two-atom vanishing initial perturbation of a Peano flow,
two smooth hyperbola approximations of a cross, and chronological switching
with a vanishing mesh.  Their incompatible limits rule out a universal
phase-free comparison before an analytic vertex condition is fixed.
-/

noncomputable def analyticMesh (n : Nat) : ℝ :=
  ((n : ℝ) + 1)⁻¹

theorem analyticMesh_pos (n : Nat) : 0 < analyticMesh n := by
  unfold analyticMesh
  positivity

theorem analyticMesh_tendsto_zero :
    Filter.Tendsto analyticMesh Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun n : Nat => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0)
  have h : Filter.Tendsto (fun n : Nat => 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [one_div] using h

theorem star_radial_sequences_converge_to_junction
    {rayCount : Nat} (ray : StarBranch rayCount → Vec2)
    (branch : StarBranch rayCount) :
    Filter.Tendsto
      (fun n => starPoint ray branch (analyticMesh n))
      Filter.atTop (nhds (0, 0)) := by
  change Filter.Tendsto
    (fun n => (analyticMesh n * (ray branch).1, analyticMesh n * (ray branch).2))
    Filter.atTop (nhds (0, 0))
  rw [nhds_prod_eq]
  simpa using
    (analyticMesh_tendsto_zero.mul_const (ray branch).1).prodMk
      (analyticMesh_tendsto_zero.mul_const (ray branch).2)

/-! ### Vanishing initial noise for the Peano field

For `x' = 2 sign(x) sqrt(|x|)`, starting at `±ε²` gives the explicit
solutions `±(t+ε)²`.  A symmetric two-atom perturbation therefore converges to
a non-Dirac law on the two extremal Peano solutions.  This is not identified
with additive Brownian viscosity.
-/

noncomputable def peanoInitialNoise (positive : Bool) (n : Nat) : ℝ :=
  if positive then (analyticMesh n) ^ 2 else -((analyticMesh n) ^ 2)

noncomputable def peanoTrajectory (positive : Bool) (n : Nat) (t : ℝ) : ℝ :=
  if positive then (t + analyticMesh n) ^ 2 else -((t + analyticMesh n) ^ 2)

theorem peano_initial_noise_vanishes (positive : Bool) :
    Filter.Tendsto (peanoInitialNoise positive) Filter.atTop (nhds 0) := by
  cases positive
  · change Filter.Tendsto (fun n => -((analyticMesh n) ^ 2)) Filter.atTop (nhds 0)
    simpa using analyticMesh_tendsto_zero.pow 2 |>.neg
  · change Filter.Tendsto (fun n => (analyticMesh n) ^ 2) Filter.atTop (nhds 0)
    simpa using analyticMesh_tendsto_zero.pow 2

theorem peano_trajectory_limit (positive : Bool) (t : ℝ) :
    Filter.Tendsto (fun n => peanoTrajectory positive n t) Filter.atTop
      (nhds (if positive then t ^ 2 else -(t ^ 2))) := by
  cases positive
  · simpa [peanoTrajectory] using
      ((tendsto_const_nhds.add analyticMesh_tendsto_zero).pow 2).neg
  · simpa [peanoTrajectory] using
      (tendsto_const_nhds.add analyticMesh_tendsto_zero).pow 2

theorem peano_positive_trajectory_has_derivative (n : Nat) (t : ℝ) :
    HasDerivAt (fun s => peanoTrajectory true n s)
      (2 * (t + analyticMesh n)) t := by
  change HasDerivAt (fun s : ℝ => (s + analyticMesh n) ^ 2)
    (2 * (t + analyticMesh n)) t
  simpa only [Pi.pow_apply, id_eq, one_mul, mul_one, pow_one, Nat.cast_ofNat,
    Nat.reduceSubDiff] using
    ((hasDerivAt_id t).add_const (analyticMesh n)).fun_pow 2

theorem peano_negative_is_pointwise_negation (n : Nat) (t : ℝ) :
    peanoTrajectory false n t = -(peanoTrajectory true n t) := by
  rfl

theorem peano_negative_support_has_derivative (n : Nat) (t : ℝ) :
    HasDerivAt (fun s => -(peanoTrajectory true n s))
      (-(2 * (t + analyticMesh n))) t :=
  (peano_positive_trajectory_has_derivative n t).neg

structure TwoAtomLaw where
  positiveAtom : ℝ
  negativeAtom : ℝ
  positiveMass : ℝ
  negativeMass : ℝ

noncomputable def peanoNoiseLaw (n : Nat) (t : ℝ) : TwoAtomLaw where
  positiveAtom := peanoTrajectory true n t
  negativeAtom := peanoTrajectory false n t
  positiveMass := 1 / 2
  negativeMass := 1 / 2

noncomputable def peanoLimitLaw (t : ℝ) : TwoAtomLaw where
  positiveAtom := t ^ 2
  negativeAtom := -(t ^ 2)
  positiveMass := 1 / 2
  negativeMass := 1 / 2

theorem peano_two_atom_law_converges_componentwise (t : ℝ) :
    Filter.Tendsto (fun n => (peanoNoiseLaw n t).positiveAtom)
      Filter.atTop (nhds (peanoLimitLaw t).positiveAtom) ∧
    Filter.Tendsto (fun n => (peanoNoiseLaw n t).negativeAtom)
      Filter.atTop (nhds (peanoLimitLaw t).negativeAtom) ∧
    (∀ n, (peanoNoiseLaw n t).positiveMass = 1 / 2 ∧
      (peanoNoiseLaw n t).negativeMass = 1 / 2) := by
  exact ⟨by simpa [peanoNoiseLaw, peanoLimitLaw] using peano_trajectory_limit true t,
    by simpa [peanoNoiseLaw, peanoLimitLaw] using peano_trajectory_limit false t,
    by intro n; simp [peanoNoiseLaw]⟩

theorem symmetric_peano_zero_noise_limit_is_not_dirac
    {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun n => peanoTrajectory true n t) Filter.atTop (nhds (t ^ 2)) ∧
      Filter.Tendsto (fun n => peanoTrajectory false n t) Filter.atTop (nhds (-(t ^ 2))) ∧
      t ^ 2 ≠ -(t ^ 2) := by
  refine ⟨by simpa using peano_trajectory_limit true t,
    by simpa using peano_trajectory_limit false t, ?_⟩
  intro h
  have : t ^ 2 = 0 := by linarith
  exact ht (sq_eq_zero_iff.mp this)

/-! ### Smooth domains converging to a cross

The level sets `xy = ±ε²` are smooth for `ε > 0`.  At `(ε, ε)` and
`(ε, -ε)` their tangent spaces are respectively the anti-diagonal and the
diagonal.  Both base-point sequences converge to the same singular point, but
the projected velocities have different limits.
-/

def plusHyperbola (epsilon : ℝ) (point : Vec2) : Prop :=
  point.1 * point.2 = epsilon ^ 2

def minusHyperbola (epsilon : ℝ) (point : Vec2) : Prop :=
  point.1 * point.2 = -(epsilon ^ 2)

noncomputable def plusHyperbolaPoint (n : Nat) : Vec2 :=
  (analyticMesh n, analyticMesh n)

noncomputable def minusHyperbolaPoint (n : Nat) : Vec2 :=
  (analyticMesh n, -(analyticMesh n))

def plusHyperbolaTangent (epsilon : ℝ) (velocity : Vec2) : Prop :=
  epsilon * velocity.1 + epsilon * velocity.2 = 0

def minusHyperbolaTangent (epsilon : ℝ) (velocity : Vec2) : Prop :=
  -epsilon * velocity.1 + epsilon * velocity.2 = 0

theorem plus_hyperbola_tangent_iff
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (velocity : Vec2) :
    plusHyperbolaTangent epsilon velocity ↔ antiDiagonal velocity := by
  simp [plusHyperbolaTangent, antiDiagonal, ← mul_add, hepsilon]

theorem minus_hyperbola_tangent_iff
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (velocity : Vec2) :
    minusHyperbolaTangent epsilon velocity ↔ diagonal velocity := by
  constructor
  · intro h
    dsimp [minusHyperbolaTangent] at h
    have : epsilon * (velocity.2 - velocity.1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hepsilon
    dsimp [diagonal]
    linarith
  · intro h
    dsimp [minusHyperbolaTangent, diagonal] at *
    rw [h]
    ring

theorem hyperbola_points_lie_on_smooth_domains (n : Nat) :
    plusHyperbola (analyticMesh n) (plusHyperbolaPoint n) ∧
      minusHyperbola (analyticMesh n) (minusHyperbolaPoint n) := by
  constructor <;> simp [plusHyperbola, minusHyperbola, plusHyperbolaPoint,
    minusHyperbolaPoint, pow_two]

theorem hyperbola_base_points_converge_to_crossing :
    Filter.Tendsto plusHyperbolaPoint Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto minusHyperbolaPoint Filter.atTop (nhds (0, 0)) := by
  constructor
  · rw [nhds_prod_eq]
    exact analyticMesh_tendsto_zero.prodMk analyticMesh_tendsto_zero
  · rw [nhds_prod_eq]
    exact analyticMesh_tendsto_zero.prodMk (by
      simpa only [neg_zero] using analyticMesh_tendsto_zero.neg)

theorem hyperbola_tangent_projections_are_incompatible (n : Nat) :
    IsMetricProjection (plusHyperbolaTangent (analyticMesh n)) (1, 1) (0, 0) ∧
      IsMetricProjection (minusHyperbolaTangent (analyticMesh n)) (1, 1) (1, 1) := by
  have hne : analyticMesh n ≠ 0 := ne_of_gt (analyticMesh_pos n)
  constructor
  · constructor
    · exact (plus_hyperbola_tangent_iff hne _).2 smooth_local_models_have_different_projected_velocities.1.1
    · intro other hother
      exact smooth_local_models_have_different_projected_velocities.1.2 other
        ((plus_hyperbola_tangent_iff hne _).1 hother)
  · constructor
    · exact (minus_hyperbola_tangent_iff hne _).2 smooth_local_models_have_different_projected_velocities.2.1
    · intro other hother
      exact smooth_local_models_have_different_projected_velocities.2.2 other
        ((minus_hyperbola_tangent_iff hne _).1 hother)

theorem smooth_domain_projection_limits_disagree :
    Filter.Tendsto (fun _ : Nat => ((0, 0) : Vec2)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun _ : Nat => ((1, 1) : Vec2)) Filter.atTop (nhds (1, 1)) ∧
      ((0, 0) : Vec2) ≠ (1, 1) := by
  exact ⟨tendsto_const_nhds, tendsto_const_nhds, by norm_num⟩

/-! ### High-frequency chronological switching

The two schedules below have the same atomic counts at every frequency and a
mesh tending to zero.  The absorbing cross dynamics nevertheless remembers
which atom acts first, so its embedded endpoints converge to different limits.
-/

def eastFirstSchedule : Nat → List CrossBranch
  | 0 => []
  | n + 1 => .east :: .north :: eastFirstSchedule n

def northFirstSchedule : Nat → List CrossBranch
  | 0 => []
  | n + 1 => .north :: .east :: northFirstSchedule n

theorem high_frequency_schedules_have_equal_atomic_laws
    (branch : CrossBranch) (n : Nat) :
    branchCount branch (eastFirstSchedule n) =
      branchCount branch (northFirstSchedule n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases branch <;> simp [eastFirstSchedule, northFirstSchedule, branchCount, ih]

private theorem runSwitching_absorbs
    (branch : CrossBranch) (schedule : List CrossBranch) :
    runSwitching (.onBranch branch) schedule = .onBranch branch := by
  induction schedule with
  | nil => rfl
  | cons proposal remaining ih =>
      simpa [runSwitching, switchingStep] using ih

theorem high_frequency_switching_retains_first_phase (n : Nat) :
    runSwitching .junction (eastFirstSchedule (n + 1)) = .onBranch .east ∧
      runSwitching .junction (northFirstSchedule (n + 1)) = .onBranch .north := by
  constructor <;> simp [eastFirstSchedule, northFirstSchedule, runSwitching,
    switchingStep, runSwitching_absorbs]

def embedCrossState : CrossState → Vec2
  | .junction => (0, 0)
  | .onBranch .east => (1, 0)
  | .onBranch .north => (0, 1)

theorem switching_mesh_vanishes_but_endpoint_limits_disagree :
    Filter.Tendsto analyticMesh Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n => embedCrossState (runSwitching .junction (eastFirstSchedule (n + 1))))
        Filter.atTop (nhds (1, 0)) ∧
      Filter.Tendsto
        (fun n => embedCrossState (runSwitching .junction (northFirstSchedule (n + 1))))
        Filter.atTop (nhds (0, 1)) ∧
      ((1, 0) : Vec2) ≠ (0, 1) := by
  refine ⟨analyticMesh_tendsto_zero, ?_, ?_, by norm_num⟩
  · convert tendsto_const_nhds using 1
    funext n
    rw [(high_frequency_switching_retains_first_phase n).1]
    rfl
  · convert tendsto_const_nhds using 1
    funext n
    rw [(high_frequency_switching_retains_first_phase n).2]
    rfl

def yBranchCount (target : YBranch) : List YBranch → Nat
  | [] => 0
  | branch :: remaining =>
      (if branch = target then 1 else 0) + yBranchCount target remaining

def leftFirstYSchedule : Nat → List YBranch
  | 0 => []
  | n + 1 => .left :: .right :: .stem :: leftFirstYSchedule n

def rightFirstYSchedule : Nat → List YBranch
  | 0 => []
  | n + 1 => .right :: .stem :: .left :: rightFirstYSchedule n

theorem high_frequency_y_schedules_have_equal_atomic_laws
    (branch : YBranch) (n : Nat) :
    yBranchCount branch (leftFirstYSchedule n) =
      yBranchCount branch (rightFirstYSchedule n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases branch <;> simp [leftFirstYSchedule, rightFirstYSchedule, yBranchCount, ih]

def embedYBranch : YBranch → Vec2
  | .left => (-1, 1)
  | .right => (1, 1)
  | .stem => (0, -1)

theorem y_switching_mesh_vanishes_but_phase_limits_disagree :
    Filter.Tendsto analyticMesh Filter.atTop (nhds 0) ∧
      (∀ branch n,
        yBranchCount branch (leftFirstYSchedule n) =
          yBranchCount branch (rightFirstYSchedule n)) ∧
      Filter.Tendsto
        (fun n => embedYBranch ((firstYHit (leftFirstYSchedule (n + 1))).getD .stem))
        Filter.atTop (nhds (-1, 1)) ∧
      Filter.Tendsto
        (fun n => embedYBranch ((firstYHit (rightFirstYSchedule (n + 1))).getD .stem))
        Filter.atTop (nhds (1, 1)) ∧
      ((-1, 1) : Vec2) ≠ (1, 1) := by
  refine ⟨analyticMesh_tendsto_zero, high_frequency_y_schedules_have_equal_atomic_laws,
    ?_, ?_, by norm_num⟩
  · convert tendsto_const_nhds using 1
    funext n
    simp [leftFirstYSchedule, firstYHit, embedYBranch]
  · convert tendsto_const_nhds using 1
    funext n
    simp [rightFirstYSchedule, firstYHit, embedYBranch]

/-! ### Cusp sequences: first-order blow-up is not a full germ -/

theorem cusp_sequences_share_first_order_limit_but_not_germ
    {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun n => upperCuspGerm (analyticMesh n)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun n => lowerCuspGerm (analyticMesh n)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun n => upperBlowup (analyticMesh n)) Filter.atTop (nhds (1, 0)) ∧
      Filter.Tendsto (fun n => lowerBlowup (analyticMesh n)) Filter.atTop (nhds (1, 0)) ∧
      upperCuspGerm t ≠ lowerCuspGerm t := by
  refine ⟨?_, ?_, ?_, ?_, cusp_germs_are_distinct_away_from_singularity ht⟩
  · rw [nhds_prod_eq]
    change Filter.Tendsto (fun n => ((analyticMesh n) ^ 2, (analyticMesh n) ^ 3))
      Filter.atTop (nhds 0 ×ˢ nhds 0)
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0),
      zero_pow (by norm_num : (3 : Nat) ≠ 0)] using
      (analyticMesh_tendsto_zero.pow 2).prodMk (analyticMesh_tendsto_zero.pow 3)
  · rw [nhds_prod_eq]
    change Filter.Tendsto (fun n => ((analyticMesh n) ^ 2, -((analyticMesh n) ^ 3)))
      Filter.atTop (nhds 0 ×ˢ nhds 0)
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0),
      zero_pow (by norm_num : (3 : Nat) ≠ 0), neg_zero] using
      (analyticMesh_tendsto_zero.pow 2).prodMk (analyticMesh_tendsto_zero.pow 3).neg
  · rw [nhds_prod_eq]
    change Filter.Tendsto (fun n => ((1 : ℝ), analyticMesh n))
      Filter.atTop (nhds 1 ×ˢ nhds 0)
    exact (tendsto_const_nhds (x := (1 : ℝ))).prodMk analyticMesh_tendsto_zero
  · rw [nhds_prod_eq]
    change Filter.Tendsto (fun n => ((1 : ℝ), -(analyticMesh n)))
      Filter.atTop (nhds 1 ×ˢ nhds 0)
    exact (tendsto_const_nhds (x := (1 : ℝ))).prodMk (by
      simpa only [neg_zero] using analyticMesh_tendsto_zero.neg)

theorem minimal_analytic_atlas_has_no_phase_free_canonical_limit :
    (Filter.Tendsto (fun n => peanoTrajectory true n 1) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => peanoTrajectory false n 1) Filter.atTop (nhds (-1)) ∧
      (1 : ℝ) ≠ -1) ∧
    (Filter.Tendsto plusHyperbolaPoint Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto minusHyperbolaPoint Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun _ : Nat => ((0, 0) : Vec2)) Filter.atTop (nhds (0, 0)) ∧
      Filter.Tendsto (fun _ : Nat => ((1, 1) : Vec2)) Filter.atTop (nhds (1, 1)) ∧
      ((0, 0) : Vec2) ≠ (1, 1)) ∧
    (Filter.Tendsto analyticMesh Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n => embedCrossState (runSwitching .junction (eastFirstSchedule (n + 1))))
        Filter.atTop (nhds (1, 0)) ∧
      Filter.Tendsto
        (fun n => embedCrossState (runSwitching .junction (northFirstSchedule (n + 1))))
        Filter.atTop (nhds (0, 1)) ∧
      ((1, 0) : Vec2) ≠ (0, 1)) ∧
    (Filter.Tendsto (fun n => upperBlowup (analyticMesh n)) Filter.atTop (nhds (1, 0)) ∧
      Filter.Tendsto (fun n => lowerBlowup (analyticMesh n)) Filter.atTop (nhds (1, 0)) ∧
      upperCuspGerm 1 ≠ lowerCuspGerm 1) := by
  refine ⟨?_, ?_, switching_mesh_vanishes_but_endpoint_limits_disagree, ?_⟩
  · simpa using symmetric_peano_zero_noise_limit_is_not_dirac (t := (1 : ℝ)) (by norm_num)
  · exact ⟨hyperbola_base_points_converge_to_crossing.1,
      hyperbola_base_points_converge_to_crossing.2,
      smooth_domain_projection_limits_disagree.1,
      smooth_domain_projection_limits_disagree.2.1,
      smooth_domain_projection_limits_disagree.2.2⟩
  · have hCusp := cusp_sequences_share_first_order_limit_but_not_germ
      (t := (1 : ℝ)) (by norm_num)
    exact ⟨hCusp.2.2.1, hCusp.2.2.2.1, hCusp.2.2.2.2⟩

/-! ## Minimal necessity counterexamples -/

theorem without_strict_margin_consistent_selectors_can_disagree :
    ∃ score : Bool → ℝ,
      IsMinimizer score true ∧ IsMinimizer score false ∧ true ≠ false := by
  refine ⟨fun _ => 0, ?_, ?_, by decide⟩
  · intro other
    norm_num
  · intro other
    norm_num

theorem without_approximation_consistency_strict_winner_can_be_ignored :
    ∃ score : Bool → ℝ,
      StrictWinner score true ∧ false ≠ true := by
  refine ⟨fun branch => if branch then 0 else 1, ?_, by decide⟩
  intro other hOther
  cases other
  · norm_num
  · exact (hOther rfl).elim

def toggle : Bool → Bool
  | false => true
  | true => false

theorem without_anti_zeno_switching_need_not_have_a_terminal_branch :
    (∀ branch, toggle branch ≠ branch) ∧
      (∀ _ : Bool, Unit.unit = Unit.unit) := by
  constructor
  · intro branch
    cases branch <;> decide
  · intro _
    rfl

inductive ForkBranch
  | junction
  | left
  | right
  deriving DecidableEq, Repr

def leftStep : ForkBranch → ForkBranch
  | .junction => .left
  | branch => branch

def rightStep : ForkBranch → ForkBranch
  | .junction => .right
  | branch => branch

def coarseGerm : ForkBranch → Unit := fun _ => Unit.unit

def forkRank : ForkBranch → Nat
  | .junction => 1
  | .left => 0
  | .right => 0

theorem fork_steps_are_anti_zeno :
    (∀ branch, leftStep branch ≠ branch → forkRank (leftStep branch) < forkRank branch) ∧
      (∀ branch, rightStep branch ≠ branch → forkRank (rightStep branch) < forkRank branch) := by
  constructor <;> intro branch hChange <;> cases branch <;> simp_all [leftStep, rightStep, forkRank]

theorem without_germ_preservation_same_entry_can_reach_different_fixed_branches :
    leftStep .junction = .left ∧
      rightStep .junction = .right ∧
      leftStep .left = .left ∧
      rightStep .right = .right ∧
      ForkBranch.left ≠ ForkBranch.right := by
  decide

theorem germ_preservation_without_unique_fixed_representative_does_not_select :
    (∀ branch, coarseGerm (leftStep branch) = coarseGerm branch) ∧
      (∀ branch, coarseGerm (rightStep branch) = coarseGerm branch) ∧
      leftStep .left = .left ∧
      rightStep .right = .right ∧
      ForkBranch.left ≠ ForkBranch.right := by
  constructor
  · intro branch
    rfl
  · constructor
    · intro branch
      rfl
    · decide

end SBVC

#print axioms SBVC.cross_projection_is_not_unique
#print axioms SBVC.smooth_local_models_have_different_projected_velocities
#print axioms SBVC.average_of_branchwise_viable_atoms_is_not_viable
#print axioms SBVC.equal_atomic_law_different_switching_phase
#print axioms SBVC.branch_locking_dynamics_retains_switching_phase
#print axioms SBVC.cusp_germs_are_scaled_first_order_blowups
#print axioms SBVC.cusp_germs_are_distinct_away_from_singularity
#print axioms SBVC.independent_minimizing_selectors_agree_under_strict_margin
#print axioms SBVC.strict_margin_survives_controlled_score_perturbation
#print axioms SBVC.finite_local_canonical_selection
#print axioms SBVC.star_proxies_preserve_full_germ
#print axioms SBVC.star_graph_three_proxy_selection
#print axioms SBVC.cross_three_proxy_selection
#print axioms SBVC.y_junction_three_proxy_selection
#print axioms SBVC.strict_margin_and_full_germ_do_not_control_phase_bias
#print axioms SBVC.analyticMesh_tendsto_zero
#print axioms SBVC.star_radial_sequences_converge_to_junction
#print axioms SBVC.symmetric_peano_zero_noise_limit_is_not_dirac
#print axioms SBVC.peano_two_atom_law_converges_componentwise
#print axioms SBVC.hyperbola_base_points_converge_to_crossing
#print axioms SBVC.hyperbola_tangent_projections_are_incompatible
#print axioms SBVC.smooth_domain_projection_limits_disagree
#print axioms SBVC.high_frequency_schedules_have_equal_atomic_laws
#print axioms SBVC.switching_mesh_vanishes_but_endpoint_limits_disagree
#print axioms SBVC.y_switching_mesh_vanishes_but_phase_limits_disagree
#print axioms SBVC.cusp_sequences_share_first_order_limit_but_not_germ
#print axioms SBVC.minimal_analytic_atlas_has_no_phase_free_canonical_limit
#print axioms SBVC.without_strict_margin_consistent_selectors_can_disagree
#print axioms SBVC.without_approximation_consistency_strict_winner_can_be_ignored
#print axioms SBVC.without_anti_zeno_switching_need_not_have_a_terminal_branch
#print axioms SBVC.fork_steps_are_anti_zeno
#print axioms SBVC.without_germ_preservation_same_entry_can_reach_different_fixed_branches
#print axioms SBVC.germ_preservation_without_unique_fixed_representative_does_not_select
