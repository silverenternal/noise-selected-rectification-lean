import FlowA.CurrentHybridReflowEvidence

/-!
# Hybrid Flow / Adaptive Reflow effectiveness contracts

This module formalizes the mathematical boundary implemented by the current
sampler:

* one round is one initial-value solve of a shared hybrid molecular state;
* coordinates use the FlowA ODE while atom, charge, and five-state pair
  probabilities use synchronized categorical transition paths;
* `R` adaptive-reflow rounds are `R` related solves, not one trajectory whose
  time interval has silently been extended;
* experts alter the same condition/residual/state surface and do not own
  private ODEs;
* empirical improvement is attributable only with paired, evaluable evidence.

No axiom or `sorry` is used.  Theorems about metric improvement are conditional
because architecture alone cannot prove pharmacological performance.
-/

namespace FlowA

/-! ## One hybrid solve per round -/

structure HybridRoundCondition where
  targetFamily : MetricFamily
  conditionDigest : Nat
  restartMemoryDigest : Nat
  frozenChannel : FlowChannel → Bool

structure HybridRoundTrace (State : Type) where
  source : State
  endpoint : State
  condition : HybridRoundCondition
  generatedObject : GeneratedObject := GeneratedObject.ligandInPocket

def runHybridRounds
    (solve : State → HybridRoundCondition → State) :
    State → List HybridRoundCondition → List State
  | state, [] => [state]
  | state, condition :: remaining =>
      state :: runHybridRounds solve (solve state condition) remaining

def solveCount (conditions : List HybridRoundCondition) : Nat :=
  conditions.length

theorem run_hybrid_rounds_has_one_more_state_than_solves
    (solve : State → HybridRoundCondition → State)
    (initial : State)
    (conditions : List HybridRoundCondition) :
    (runHybridRounds solve initial conditions).length = solveCount conditions + 1 := by
  induction conditions generalizing initial with
  | nil => simp [runHybridRounds, solveCount]
  | cons condition remaining ih =>
      simp [runHybridRounds, solveCount, ih]

theorem one_round_is_one_solve_with_source_and_endpoint
    (solve : State → HybridRoundCondition → State)
    (initial : State)
    (condition : HybridRoundCondition) :
    solveCount [condition] = 1 ∧
      runHybridRounds solve initial [condition] =
        [initial, solve initial condition] := by
  simp [solveCount, runHybridRounds]

theorem adaptive_reflow_R_rounds_are_R_initial_value_solves
    (solve : State → HybridRoundCondition → State)
    (initial : State)
    (conditions : List HybridRoundCondition) :
    (runHybridRounds solve initial conditions).length - 1 = conditions.length := by
  rw [run_hybrid_rounds_has_one_more_state_than_solves]
  simp [solveCount]

def rhsEvaluationCount (steps : Nat) (heun : Bool) : Nat :=
  if heun then 2 * steps else steps

theorem heun_rhs_evaluations_do_not_create_extra_reflow_solves
    (conditions : List HybridRoundCondition)
    (steps : Nat) :
    rhsEvaluationCount steps true = 2 * steps ∧
      solveCount conditions = conditions.length := by
  simp [rhsEvaluationCount, solveCount]

/-! ## Necessary causes of a changed deterministic endpoint -/

theorem unchanged_source_and_condition_replay_the_same_endpoint
    (solve : State → HybridRoundCondition → State)
    {source₀ source₁ : State}
    {condition₀ condition₁ : HybridRoundCondition}
    (sourceSame : source₁ = source₀)
    (conditionSame : condition₁ = condition₀) :
    solve source₁ condition₁ = solve source₀ condition₀ := by
  cases sourceSame
  cases conditionSame
  rfl

theorem deterministic_endpoint_change_requires_source_or_condition_change
    (solve : State → HybridRoundCondition → State)
    {source₀ source₁ : State}
    {condition₀ condition₁ : HybridRoundCondition}
    (endpointChanged : solve source₀ condition₀ ≠ solve source₁ condition₁) :
    source₀ ≠ source₁ ∨ condition₀ ≠ condition₁ := by
  by_cases sourceChanged : source₀ = source₁
  · right
    intro conditionSame
    apply endpointChanged
    cases sourceChanged
    cases conditionSame
    rfl
  · exact Or.inl sourceChanged

def applyExpertCondition
    (consumed : Bool)
    (expertDelta : HybridRoundCondition → HybridRoundCondition)
    (base : HybridRoundCondition) : HybridRoundCondition :=
  if consumed then expertDelta base else base

theorem routed_but_unconsumed_expert_is_conditionally_null
    (expertDelta : HybridRoundCondition → HybridRoundCondition)
    (base : HybridRoundCondition) :
    applyExpertCondition false expertDelta base = base := by
  simp [applyExpertCondition]

theorem routed_but_unconsumed_expert_cannot_change_deterministic_endpoint
    (solve : State → HybridRoundCondition → State)
    (expertDelta : HybridRoundCondition → HybridRoundCondition)
    (source : State)
    (base : HybridRoundCondition) :
    solve source (applyExpertCondition false expertDelta base) =
      solve source base := by
  simp [applyExpertCondition]

theorem consumed_identity_expert_is_also_conditionally_null
    (base : HybridRoundCondition) :
    applyExpertCondition true (fun condition => condition) base = base := by
  simp [applyExpertCondition]

theorem consumed_identity_expert_cannot_change_deterministic_endpoint
    (solve : State → HybridRoundCondition → State)
    (source : State)
    (base : HybridRoundCondition) :
    solve source (applyExpertCondition true (fun condition => condition) base) =
      solve source base := by
  simp [applyExpertCondition]

/-! ## Metric observability and channel freezing -/

theorem deterministic_metric_change_requires_semantic_state_change
    (semanticScore : SemanticState → Nat)
    {before after : SemanticState}
    (scoreChanged : semanticScore before ≠ semanticScore after) :
    before ≠ after := by
  intro stateSame
  apply scoreChanged
  cases stateSame
  rfl

theorem unchanged_semantic_state_cannot_change_deterministic_metric
    (semanticScore : SemanticState → Nat)
    {before after : SemanticState}
    (stateSame : before = after) :
    semanticScore before = semanticScore after := by
  cases stateSame
  rfl

theorem frozen_observable_cannot_improve_its_metric
    (projection : State → Observable)
    (utility : Observable → Nat)
    {before after : State}
    (frozen : projection before = projection after) :
    utility (projection before) = utility (projection after) := by
  exact congrArg utility frozen

def conditionInsensitiveSolver
    (source : State)
    (_condition : HybridRoundCondition) : State :=
  source

theorem changed_condition_without_rhs_sensitivity_leaves_endpoint_unchanged
    (source : State)
    (condition₀ condition₁ : HybridRoundCondition)
    (_conditionChanged : condition₀ ≠ condition₁) :
    conditionInsensitiveSolver source condition₀ =
      conditionInsensitiveSolver source condition₁ := by
  rfl

theorem changed_condition_without_rhs_sensitivity_leaves_metric_unchanged
    (metric : State → Nat)
    (source : State)
    (condition₀ condition₁ : HybridRoundCondition)
    (_conditionChanged : condition₀ ≠ condition₁) :
    metric (conditionInsensitiveSolver source condition₀) =
      metric (conditionInsensitiveSolver source condition₁) := by
  rfl

def constantSemanticMetric (_state : State) : Nat := 0

theorem semantic_change_without_metric_sensitivity_does_not_imply_gain
    {before after : State}
    (_semanticChanged : before ≠ after) :
    constantSemanticMetric before = constantSemanticMetric after := by
  rfl

/-! ## Proxy improvement is not true-metric improvement -/

def counterexampleProxyUtility : Bool → Nat
  | false => 0
  | true => 1

def counterexampleTrueUtility : Bool → Nat
  | false => 1
  | true => 0

theorem proxy_gain_can_strictly_reverse_the_true_metric :
    ∃ before after,
      counterexampleProxyUtility before < counterexampleProxyUtility after ∧
      counterexampleTrueUtility after < counterexampleTrueUtility before := by
  exact ⟨false, true, by decide, by decide⟩

def OrderPreservingProxy
    (proxy trueMetric : State → Nat) : Prop :=
  ∀ {before after}, proxy before < proxy after →
    trueMetric before ≤ trueMetric after

theorem calibrated_proxy_prevents_strict_true_metric_reversal
    (proxy trueMetric : State → Nat)
    (calibrated : OrderPreservingProxy proxy trueMetric)
    {before after : State}
    (proxyImproved : proxy before < proxy after) :
    ¬ trueMetric after < trueMetric before := by
  have nondecreasing := calibrated proxyImproved
  exact Nat.not_lt_of_ge nondecreasing

/-! ## Upstream stage bottlenecks -/

structure CandidateStageOutcome where
  materialized : Bool
  posebustersPass : Bool
  qedReady : Bool
  gninaReady : Bool

def EndToEndMetricReady (outcome : CandidateStageOutcome) : Prop :=
  outcome.materialized = true ∧
  outcome.posebustersPass = true ∧
  outcome.qedReady = true ∧
  outcome.gninaReady = true

theorem end_to_end_metric_readiness_requires_materialization
    {outcome : CandidateStageOutcome}
    (ready : EndToEndMetricReady outcome) :
    outcome.materialized = true :=
  ready.1

theorem materialization_failure_blocks_full_endpoint_success
    {outcome : CandidateStageOutcome}
    (failed : outcome.materialized = false) :
    ¬ EndToEndMetricReady outcome := by
  intro ready
  have materialized := ready.1
  rw [failed] at materialized
  exact Bool.noConfusion materialized

theorem full_endpoint_success_implies_every_downstream_metric_is_ready
    {outcome : CandidateStageOutcome}
    (ready : EndToEndMetricReady outcome) :
    outcome.posebustersPass = true ∧
      outcome.qedReady = true ∧
      outcome.gninaReady = true := by
  exact ⟨ready.2.1, ready.2.2.1, ready.2.2.2⟩

/-! ## Conditional multi-objective effectiveness -/

abbrev MetricUtility := MetricFamily → Nat

def NonRegressive (before after : MetricUtility) : Prop :=
  ∀ family, before family ≤ after family

structure CertifiedRoundGain (before after : MetricUtility) where
  target : MetricFamily
  sameGeneratedObject : Prop
  sourceOrConditionChanged : Prop
  expertOutputConsumed : Prop
  pairedFixedDenominator : Prop
  semanticMoleculeChanged : Prop
  targetMetricEvaluable : Prop
  targetStrictlyImproved : before target < after target
  allFamiliesNonRegressive : NonRegressive before after

theorem certified_round_gain_is_real_target_gain
    {before after : MetricUtility}
    (certificate : CertifiedRoundGain before after) :
    before certificate.target < after certificate.target ∧
      ∀ family, before family ≤ after family := by
  exact ⟨certificate.targetStrictlyImproved, certificate.allFamiliesNonRegressive⟩

theorem two_certified_target_gains_compose
    {before middle after : MetricUtility}
    {target : MetricFamily}
    (first : before target < middle target)
    (second : middle target < after target) :
    before target < after target :=
  Nat.lt_trans first second

theorem non_regression_is_transitive
    {before middle after : MetricUtility}
    (first : NonRegressive before middle)
    (second : NonRegressive middle after) :
    NonRegressive before after := by
  intro family
  exact Nat.le_trans (first family) (second family)

theorem later_non_regressive_round_preserves_earlier_strict_gain
    {before middle after : MetricUtility}
    {target : MetricFamily}
    (earlierGain : before target < middle target)
    (laterNonRegression : NonRegressive middle after) :
    before target < after target := by
  exact Nat.lt_of_lt_of_le earlierGain (laterNonRegression target)

/-! ## Recorded metric evidence and current claim boundary -/

def AtLeastPercent (numerator denominator percent : Nat) : Prop :=
  0 < denominator ∧ percent * denominator ≤ 100 * numerator

def AtMostPercent (numerator denominator percent : Nat) : Prop :=
  0 < denominator ∧ 100 * numerator ≤ percent * denominator

structure EndpointMetricSnapshot where
  attempts : Nat
  evaluatorReady : Nat
  posebustersPass : Nat
  qedMeanX10000 : Int
  gninaMeanX10000 : Int
  currentRoute : Bool
  endToEnd : Bool
  targetDisjoint : Bool
  rawModelOnly : Bool

def ClosesCurrentRawEndpointClaim (snapshot : EndpointMetricSnapshot) : Prop :=
  snapshot.currentRoute = true ∧
  snapshot.endToEnd = true ∧
  snapshot.targetDisjoint = true ∧
  snapshot.rawModelOnly = true ∧
  0 < snapshot.attempts ∧
  snapshot.evaluatorReady ≤ snapshot.attempts

def protectedHistorical64Snapshot : EndpointMetricSnapshot where
  attempts := hybridEvidenceHistoricalAttempts
  evaluatorReady := hybridEvidenceHistoricalEvaluatorReady
  posebustersPass := hybridEvidenceHistoricalPoseBustersPass
  qedMeanX10000 := hybridEvidenceHistoricalQEDMeanX10000
  gninaMeanX10000 := hybridEvidenceHistoricalGNINAMeanX10000
  currentRoute := hybridEvidenceHistoricalCurrentRoute
  endToEnd := true
  targetDisjoint := hybridEvidenceHistoricalTargetDisjoint
  rawModelOnly := hybridEvidenceHistoricalRawModelOnly

theorem protected_historical_posebusters_exceeds_ninety_percent_overall :
    AtLeastPercent
      protectedHistorical64Snapshot.posebustersPass
      protectedHistorical64Snapshot.attempts
      90 := by
  change 0 < 64 ∧ 90 * 64 ≤ 100 * 58
  decide

theorem protected_historical_posebusters_exceeds_ninety_percent_when_available :
    AtLeastPercent
      protectedHistorical64Snapshot.posebustersPass
      protectedHistorical64Snapshot.evaluatorReady
      90 := by
  change 0 < 61 ∧ 90 * 61 ≤ 100 * 58
  decide

theorem protected_historical_qed_and_gnina_values_are_preserved :
    protectedHistorical64Snapshot.qedMeanX10000 = 1751 ∧
      protectedHistorical64Snapshot.gninaMeanX10000 = -7400 := by
  simp [
    protectedHistorical64Snapshot,
    hybridEvidenceHistoricalQEDMeanX10000,
    hybridEvidenceHistoricalGNINAMeanX10000,
  ]

theorem protected_historical_panel_cannot_close_current_raw_claim :
    ¬ ClosesCurrentRawEndpointClaim protectedHistorical64Snapshot := by
  simp [
    ClosesCurrentRawEndpointClaim,
    protectedHistorical64Snapshot,
    hybridEvidenceHistoricalCurrentRoute,
  ]

structure SemanticDecoderSnapshot where
  processedRows : Nat
  fiveStateMacroF1X10000 : Nat
  aromaticEdgeF1X10000 : Nat
  chargedAtomMacroF1X10000 : Nat
  pairEceX10000 : Nat
  connectedPassX10000 : Nat
  sanitizePassX10000 : Nat
  endToEndPocketGeneration : Bool

def recordedSemanticDecoderSnapshot : SemanticDecoderSnapshot where
  processedRows := hybridEvidenceSemanticProcessedRows
  fiveStateMacroF1X10000 := hybridEvidenceSemanticFiveStateMacroF1X10000
  aromaticEdgeF1X10000 := hybridEvidenceSemanticAromaticEdgeF1X10000
  chargedAtomMacroF1X10000 := hybridEvidenceSemanticChargedAtomMacroF1X10000
  pairEceX10000 := hybridEvidenceSemanticPairEceX10000
  connectedPassX10000 := hybridEvidenceSemanticConnectedPassX10000
  sanitizePassX10000 := hybridEvidenceSemanticSanitizePassX10000
  endToEndPocketGeneration := hybridEvidenceSemanticIsEndToEnd

theorem semantic_decoder_snapshot_preserves_recorded_subsystem_metrics :
    recordedSemanticDecoderSnapshot.processedRows = 255 ∧
      recordedSemanticDecoderSnapshot.fiveStateMacroF1X10000 = 9326 ∧
      recordedSemanticDecoderSnapshot.aromaticEdgeF1X10000 = 9983 ∧
      recordedSemanticDecoderSnapshot.chargedAtomMacroF1X10000 = 5881 ∧
      recordedSemanticDecoderSnapshot.pairEceX10000 = 109 := by
  simp [
    recordedSemanticDecoderSnapshot,
    hybridEvidenceSemanticProcessedRows,
    hybridEvidenceSemanticFiveStateMacroF1X10000,
    hybridEvidenceSemanticAromaticEdgeF1X10000,
    hybridEvidenceSemanticChargedAtomMacroF1X10000,
    hybridEvidenceSemanticPairEceX10000,
  ]

theorem semantic_decoder_subsystem_result_is_not_endpoint_generation_evidence :
    recordedSemanticDecoderSnapshot.endToEndPocketGeneration = false := by
  simp [recordedSemanticDecoderSnapshot, hybridEvidenceSemanticIsEndToEnd]

def freshCurrentRouteEndpointPanelPresent : Bool :=
  hybridEvidenceCurrentRouteEndpointPanelPresent

theorem current_effectiveness_claim_is_blocked_until_fresh_panel_exists :
    freshCurrentRouteEndpointPanelPresent = false := by
  simp [
    freshCurrentRouteEndpointPanelPresent,
    hybridEvidenceCurrentRouteEndpointPanelPresent,
  ]

/-! ## Artifact-backed execution and guidance witnesses -/

theorem latest_probe_consumes_mechanism_adapters_but_does_not_route_flowoe :
    hybridEvidenceProbeDiagnosticOnly = true ∧
      hybridEvidenceProbeOptimizerUpdates = 2 ∧
      hybridEvidenceProbeAdapterEnabled = true ∧
      hybridEvidenceProbeAdapterCount = 12 ∧
      hybridEvidenceProbeAdapterConsumedEffectX10000 = 10000 ∧
      hybridEvidenceProbeRouterEnabled = false ∧
      hybridEvidenceProbeRouterRouteCount = 0 ∧
      hybridEvidenceProbeRouterCoverageX10000 = 0 := by
  simp [
    hybridEvidenceProbeDiagnosticOnly,
    hybridEvidenceProbeOptimizerUpdates,
    hybridEvidenceProbeAdapterEnabled,
    hybridEvidenceProbeAdapterCount,
    hybridEvidenceProbeAdapterConsumedEffectX10000,
    hybridEvidenceProbeRouterEnabled,
    hybridEvidenceProbeRouterRouteCount,
    hybridEvidenceProbeRouterCoverageX10000,
  ]

theorem latest_probe_witnesses_missing_teacher_supervision :
    hybridEvidenceProbeMissingTeacherLossCount = 2 := by
  simp [hybridEvidenceProbeMissingTeacherLossCount]

theorem latest_gnina_surrogate_is_split_safe_but_not_guidance_ready :
    hybridEvidenceGNINATargetDisjoint = true ∧
      hybridEvidenceGNINATargetOverlapCount = 0 ∧
      hybridEvidenceGNINAHeldoutExamples = 277 ∧
      hybridEvidenceGNINAMaeX10000 = 17714 ∧
      hybridEvidenceGNINAMaeThresholdX10000 = 15000 ∧
      hybridEvidenceGNINAPairwiseAvailable = false ∧
      hybridEvidenceGNINAPairCount = 0 ∧
      hybridEvidenceGNINAGuidanceEnabled = false ∧
      hybridEvidenceGNINAClaimReady = false := by
  simp [
    hybridEvidenceGNINATargetDisjoint,
    hybridEvidenceGNINATargetOverlapCount,
    hybridEvidenceGNINAHeldoutExamples,
    hybridEvidenceGNINAMaeX10000,
    hybridEvidenceGNINAMaeThresholdX10000,
    hybridEvidenceGNINAPairwiseAvailable,
    hybridEvidenceGNINAPairCount,
    hybridEvidenceGNINAGuidanceEnabled,
    hybridEvidenceGNINAClaimReady,
  ]

theorem latest_gnina_mae_exceeds_admission_threshold :
    hybridEvidenceGNINAMaeThresholdX10000 < hybridEvidenceGNINAMaeX10000 := by
  decide

/-! ## Diagnostic consequences -/

inductive MetricStallCause where
  | unchangedSourceAndCondition
  | expertRoutedButNotConsumed
  | targetObservableFrozen
  | proxyNotOrderPreserving
  | upstreamMaterializationFailure
  | missingCurrentRoutePanel
  | routerDisabledOrZeroRoute
  | missingTeacherSupervision
  | gninaProxyNotGuidanceReady
  deriving DecidableEq, Repr

def formallyWitnessedStallCauses : List MetricStallCause :=
  [ MetricStallCause.unchangedSourceAndCondition,
    MetricStallCause.expertRoutedButNotConsumed,
    MetricStallCause.targetObservableFrozen,
    MetricStallCause.proxyNotOrderPreserving,
    MetricStallCause.upstreamMaterializationFailure,
    MetricStallCause.missingCurrentRoutePanel,
    MetricStallCause.routerDisabledOrZeroRoute,
    MetricStallCause.missingTeacherSupervision,
    MetricStallCause.gninaProxyNotGuidanceReady ]

def StallCauseWitness : MetricStallCause → Prop
  | MetricStallCause.unchangedSourceAndCondition =>
      ∀ (solve : Nat → HybridRoundCondition → Nat)
        (source : Nat) (condition : HybridRoundCondition),
        solve source condition = solve source condition
  | MetricStallCause.expertRoutedButNotConsumed =>
      ∀ (solve : Nat → HybridRoundCondition → Nat)
        (expertDelta : HybridRoundCondition → HybridRoundCondition)
        (source : Nat) (condition : HybridRoundCondition),
        solve source (applyExpertCondition false expertDelta condition) =
          solve source condition
  | MetricStallCause.targetObservableFrozen =>
      ∀ (projection : Nat → Nat) (utility : Nat → Nat)
        (before after : Nat),
        projection before = projection after →
          utility (projection before) = utility (projection after)
  | MetricStallCause.proxyNotOrderPreserving =>
      ∃ before after,
        counterexampleProxyUtility before < counterexampleProxyUtility after ∧
        counterexampleTrueUtility after < counterexampleTrueUtility before
  | MetricStallCause.upstreamMaterializationFailure =>
      ∀ outcome : CandidateStageOutcome,
        outcome.materialized = false → ¬ EndToEndMetricReady outcome
  | MetricStallCause.missingCurrentRoutePanel =>
      freshCurrentRouteEndpointPanelPresent = false
  | MetricStallCause.routerDisabledOrZeroRoute =>
      hybridEvidenceProbeRouterEnabled = false ∧
        hybridEvidenceProbeRouterRouteCount = 0
  | MetricStallCause.missingTeacherSupervision =>
      0 < hybridEvidenceProbeMissingTeacherLossCount
  | MetricStallCause.gninaProxyNotGuidanceReady =>
      hybridEvidenceGNINAGuidanceEnabled = false ∧
        hybridEvidenceGNINAClaimReady = false ∧
        hybridEvidenceGNINAMaeThresholdX10000 < hybridEvidenceGNINAMaeX10000

theorem every_stall_cause_has_a_mathematical_or_artifact_witness :
    ∀ cause, StallCauseWitness cause := by
  intro cause
  cases cause with
  | unchangedSourceAndCondition =>
      simp [StallCauseWitness]
  | expertRoutedButNotConsumed =>
      intro solve expertDelta source condition
      exact routed_but_unconsumed_expert_cannot_change_deterministic_endpoint
        solve expertDelta source condition
  | targetObservableFrozen =>
      intro projection utility before after frozen
      exact frozen_observable_cannot_improve_its_metric projection utility frozen
  | proxyNotOrderPreserving =>
      exact proxy_gain_can_strictly_reverse_the_true_metric
  | upstreamMaterializationFailure =>
      intro outcome failed
      exact materialization_failure_blocks_full_endpoint_success failed
  | missingCurrentRoutePanel =>
      exact current_effectiveness_claim_is_blocked_until_fresh_panel_exists
  | routerDisabledOrZeroRoute =>
      exact ⟨rfl, rfl⟩
  | missingTeacherSupervision =>
      simp [StallCauseWitness, hybridEvidenceProbeMissingTeacherLossCount]
  | gninaProxyNotGuidanceReady =>
      exact ⟨rfl, rfl, latest_gnina_mae_exceeds_admission_threshold⟩

theorem witnessed_stall_cause_inventory_is_complete :
    ∀ cause, cause ∈ formallyWitnessedStallCauses := by
  intro cause
  cases cause <;> simp [formallyWitnessedStallCauses]

theorem architecture_support_and_empirical_effectiveness_are_separate :
    FlowMatchingImplementationSound currentFlowMatchingImplementation ∧
      InferenceRuntimeSound currentInferenceRuntime ∧
      freshCurrentRouteEndpointPanelPresent = false := by
  exact
    ⟨current_flow_matching_implementation_is_sound,
     current_inference_runtime_is_sound,
     rfl⟩

end FlowA
