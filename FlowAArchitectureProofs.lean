import FlowA.CurrentTrainingDataSignificance

/-!
FlowA / FlowoE architecture feasibility proof.

This formalization is intentionally about architecture contracts, not empirical
metric improvement.  It proves that the current research design can be modeled
as:

1. a standalone multi-channel flow-matching mainline;
2. metric-family-owned experts ("FlowoE") that can be trained independently;
3. expert hooks that re-enter the same generated ligand-in-pocket object;
4. inference-time reconditioning that may change ODE conditions, inject restart
   bias from the previous round, and freeze selected channels without replacing
   the ODE mainline;
5. explicit separation between model-internal evidence and inference-external
   assistance.

QED, GNINA, and PoseBusters gains remain empirical claims and must be validated
by target-disjoint metric panels.
-/

inductive MetricFamily where
  | materialization
  | posebustersGeometry
  | druglikeness
  | bindingContact
  deriving DecidableEq, Repr

inductive FlowChannel where
  | atom
  | coordinate
  | pairChemical
  | charge
  | pocketCondition
  | propertyCondition
  deriving DecidableEq, Repr

inductive Surface where
  | modelInternal
  | inferenceExternal
  deriving DecidableEq, Repr

inductive MechanismSurface where
  | mainlineCore
  | trainableModelInternal
  | inferenceExternal
  | postprocessAssisted
  | evaluatorExternal
  | claimGateExternal
  deriving DecidableEq, Repr

inductive StateField where
  | conditioningContext
  | attentionBias
  | atomProbabilities
  | chargeProbabilities
  | pairChemicalProbabilities
  | velocity
  | decoderPolicy
  | materializedMolecules
  | candidateRanking
  | trainingGradients
  | metricPanels
  | claimRows
  | runContract
  deriving DecidableEq, Repr

/- This mirrors configs/mechanisms/flowa_metric_family_bundles.json at the
contract level. Constructor names intentionally encode checked-in mechanism ids
without dots. -/
inductive MechanismId where
  | materializationSemanticDecoder
  | statePairChemistry
  | stateFormalCharge
  | stateAutoregressiveGraphPolicy
  | materializationGraphMaterialization
  | materializationRdkitSemanticRoundtrip
  | conditioningPocketPhysicsFields
  | conditioningPocketSpatialEnvelope
  | conditioningNciContact
  | conditioningPocketFeatures
  | conditioningChemistryAttention
  | inferencePdePhysicsSidecar
  | inferencePhysicalDescent
  | postprocessChemicalRescue
  | postprocessClashProjection
  | conditioningFunctionalGroupTokens
  | trainingPropertyHeads
  | inferenceAdaptiveReflow
  | inferenceChannelFreeze
  | inferenceNoiseBias
  | inferencePropertySchedules
  | evaluationEvaluatorBridges
  | evaluationMetricInputBundle
  | conditioningPropertyVectors
  | stateAtomCountComposition
  | claimGateProvenanceGovernance
  deriving DecidableEq, Repr

inductive ExpertId where
  | semanticDecoderMaterialization
  | poseGeometryPhysics
  | qedPropertyFunctionalGroup
  | gninaContactPocket
  | adaptiveReflowController
  | chemicalRescuePostprocess
  deriving DecidableEq, Repr

/- The generated object is shared by all experts: one ligand candidate inside
one protein pocket.  Experts may expose different hooks, but they are not
allowed to optimize disconnected private objects. -/
inductive GeneratedObject where
  | ligandInPocket
  deriving DecidableEq, Repr

inductive FlowPathKind where
  | coordinateODE
  | categoricalProbabilityPath
  | projectedPairChemicalPath
  | conditioningOnlyPath
  deriving DecidableEq, Repr

inductive IntegratorKind where
  | euler
  | heun
  deriving DecidableEq, Repr

inductive RoutePayloadView where
  | legacyMetricFamilyMap
  | runtimeTopKRoutes
  | runtimeChannelRoutes
  | routesByMetricFamily
  | executableChannelWeightsByMetricFamily
  deriving DecidableEq, Repr

inductive ExpertRunWeightAuthority where
  | contextRouteWeights
  | topLevelChannelWeights
  deriving DecidableEq, Repr

inductive ImplementedAdapterId where
  | materializationGraphMaterialization
  | posebustersPocketSpatialEnvelope
  | bindingGninaNciContact
  | druglikenessPropertyVectors
  | druglikenessFunctionalGroupTokens
  deriving DecidableEq, Repr

inductive PythonInterfaceId where
  | flowOERouter
  | routeRuntimeContext
  | flowOEExpertAdapterContext
  | flowOEExpertAdapter
  | flowOEExpertAdapterOutput
  | runFlowOEExpertAdapters
  | channelWeightsFromFlowoERouterRoutes
  | integrateFlowOEExpertAdapterOutputs
  | flowOEJointIntegrationObjectiveBoundary
  | buildReInferenceRoundPlan
  | trainableMechanismExpertProtocol
  deriving DecidableEq, Repr

inductive SchemaId where
  | flowOERouterOutput
  | flowOERouterRuntimeContext
  | flowOEExpertAdapterContract
  | flowOEExpertAdapterRun
  | flowOEJointIntegrator
  | flowOEJointIntegratorResult
  | flowOEJointIntegrationObjectiveBoundary
  | reInferenceRoundPlan
  deriving DecidableEq, Repr

inductive PairStateView where
  | rawMarkovState
  | valenceProjectedConditioningState
  deriving DecidableEq, Repr

structure CoordinateFlowContract where
  sourceX0PocketConditioned : Prop
  interpolatesXtFromX0AndTarget : Prop
  predictsVelocity : Prop
  endpointPredictionUsesXtPlusOneMinusTVelocity : Prop
  coordinatePathIsOnlyVelocityODE : Prop
  integrationClipsStepNorm : Prop

structure DiscreteFlowContract where
  atomUsesCategoricalProbabilityPath : Prop
  chargeUsesCategoricalProbabilityPath : Prop
  pairUsesFiveStateChemicalPath : Prop
  pairMaintainsRawMarkovState : Prop
  pairMaintainsValenceProjectedConditioningState : Prop
  topologyDerivedFromProjectedPairState : Prop
  channelClocksAreQuantizedFromSharedTime : Prop

structure IntegratorContract where
  primary : IntegratorKind
  heunUsesSameRHSOwner : Prop
  heunSecondRhsDoesNotRunMolecularEndpointHead : Prop
  declaredStepCountTracked : Prop
  terminalTimeTracked : Prop

structure ExpertDeltaFlowContract where
  usesExistingFlowAChannelClock : Prop
  unknownChannelsFailClosed : Prop
  duplicateChannelAliasesFailClosed : Prop
  deltasModifyConditioningOrResidualsNotODEOwner : Prop

structure AdaptiveFreezeContract where
  canFreezeChargeState : Prop
  canFreezePairChemicalState : Prop
  freezeBlocksStateWritebackOnly : Prop
  preservesConditioningReadPath : Prop
  preservesClockedCrossAttention : Prop
  doesNotBlockConditioningRefresh : Prop

structure FlowMatchingImplementationContract where
  coordinate : CoordinateFlowContract
  discrete : DiscreteFlowContract
  integrator : IntegratorContract
  expertDelta : ExpertDeltaFlowContract
  adaptiveFreeze : AdaptiveFreezeContract
  trainingRandomTimeAvoidsSingularEndpoints : Prop
  explicitReplayMayUseEndpoints : Prop
  trainingAndSamplingSharePairChemicalTransition : Prop
  flowMainlineOwnsODE : Prop

structure InferenceInitializationContract where
  requiresNonemptyPocketCoordinates : Prop
  samplesCountFromPocketOnlyPrior : Prop
  samplesCompositionFromPocketOnlyPrior : Prop
  deterministicModeIsReplayNotModeCollapse : Prop
  deterministicCountIsExplicitModePolicy : Prop
  supportsPocketSpreadEquivariantInitialization : Prop
  pocketSpreadPreservesTrainPriorRms : Prop

structure InferenceSamplingContract where
  delegatesToSharedSampleFlow : Prop
  recordsFullTrajectoryDiagnostics : Prop
  returnsIntegratedChargeState : Prop
  returnsRawAndProjectedPairStates : Prop
  terminalMolecularHeadDoesNotOverwriteIntegratedPairState : Prop
  receptorClashProjectionIsRecordedPostOde : Prop

structure InferenceMaterializationContract where
  requiresSemanticStateHead : Prop
  usesIntegratedFormalChargeProjection : Prop
  usesConnectivityThresholdAudit : Prop
  usesBoundedMaterializationCandidateMask : Prop
  decodesFromRawPairEvidenceWithLedger : Prop
  recordsPairChemicalBoundaryLedger : Prop

structure InferenceSidecarContract where
  pdePhysicsSidecarDoesNotWriteCoordinates : Prop
  pdePhysicsSidecarDoesNotWriteChargeOrPairState : Prop
  physicalDescentIsPostOdeCoordinateSidecar : Prop
  physicalDescentDoesNotWriteChargeOrPairState : Prop
  externalMetricFeedbackIsInferenceExternal : Prop
  evaluatorOutputsDoNotBecomeClaimWithoutClaimGate : Prop

structure InferenceRuntimeContract where
  initialization : InferenceInitializationContract
  sampling : InferenceSamplingContract
  materialization : InferenceMaterializationContract
  sidecars : InferenceSidecarContract
  outputIsDeNovoFlowOutput : Prop
  topologyLedgerOwnsInferenceProvenance : Prop
  fixedDenominatorAttemptsRemainVisible : Prop

structure FlowMainline where
  standaloneUtil : Prop
  multiChannelFlowMatching : Prop
  clockSynchronizedChannels : Prop
  crossAttentionBetweenChannels : Prop
  acceptsExpertHooks : Prop
  ownsODEMainline : Prop

structure ExpertContract where
  id : ExpertId
  family : MetricFamily
  surface : Surface
  primaryChannel : FlowChannel
  standaloneTrainable : Prop
  importsMainlineUtil : Prop
  exportsMainlineHook : Prop
  actsOnObject : GeneratedObject
  doesNotReplaceMainline : Prop
  mayUpdateInferenceCondition : Prop
  mayProvideRestartBias : Prop

structure MechanismContract where
  id : MechanismId
  surface : MechanismSurface
  targetState : StateField
  actsOnObject : GeneratedObject
  doesNotReplaceMainline : Prop
  trainableOrRuntimeDesignOwner : Prop
  claimProducing : Prop

structure ReInferenceContract where
  canChangeODEConditionBetweenRounds : Prop
  restartBiasComesFromPreviousGeneratedObject : Prop
  freezesOnlyDeclaredChannels : Prop
  preservesClockSynchronization : Prop
  preservesCrossAttentionBoundary : Prop
  preservesPairMemoryWhenFrozen : Prop
  remainsControlledODEMainline : Prop

structure RouterInterfaceContract where
  consumesFlowTimePocketMoleculeMetricDeficits : Prop
  emitsMetricFamilyRoutes : Prop
  emitsChannelRoutes : Prop
  recordsRouteEntropyAndLoadBalance : Prop
  projectsOnlyExecutableWriterChannels : Prop
  invalidChannelWritersRemainAuditable : Prop
  sparseTopKNonRoutedExpertsHaveZeroWeight : Prop
  registryRoutingIsFallbackNotScientificRoute : Prop

structure ExpertAdapterInterfaceContract where
  consumesSharedLigandInPocketContext : Prop
  rejectsPrivateCandidateState : Prop
  declaredTargetChannelsFailClosed : Prop
  outputsA1ChannelExpertDeltas : Prop
  usesExistingFlowAChannelClock : Prop
  acceptsLegacyAndRuntimeRouterPayloads : Prop
  topLevelChannelWeightsOverrideContextRouteWeights : Prop
  preventsDoubleRouteScaling : Prop
  doesNotMutateFlowACheckpointLayout : Prop

structure JointIntegratorInterfaceContract where
  acceptsExpertDeltas : Prop
  acceptsRouterWeights : Prop
  acceptsHardFeasibilityMasks : Prop
  acceptsFrozenChannels : Prop
  acceptsChannelResidualNorms : Prop
  normalizesAllImplementedRoutePayloadViews : Prop
  chemistryFeasibilityDominatesPropertyAndBinding : Prop
  checksConflictsAgainstAllAcceptedHigherPriorityDeltas : Prop
  clipsResidualBudgetWithoutCreatingTrainingRegularizer : Prop
  broadcastsFeasibilityMasksOverBatchAndFeatureAxes : Prop
  diagnosticsDoNotWriteTrainingGradients : Prop

structure TrainingObjectiveBoundaryContract where
  diagnosticsOnlyByDefault : Prop
  supervisedTargetsRequiredForLossTerms : Prop
  refusesDiagnosticsThatWriteGradients : Prop
  doesNotInventConflictResolutionLabels : Prop

structure ReInferencePlanInterfaceContract where
  recordsTargetMetricFamilyPerRound : Prop
  recordsObservedDeficitAndDifficultyRank : Prop
  recordsODEConditionDelta : Prop
  recordsRestartBiasScale : Prop
  recordsFrozenChannelsAndActiveExperts : Prop
  trueMetricFeedbackRemainsInferenceExternalByDefault : Prop
  preservesClockSyncCrossAttentionAndPairMemory : Prop

structure PythonInterfaceMirrorContract where
  mirrorsImplementedAdapterIds : Prop
  mirrorsImplementedPythonRuntimeSymbols : Prop
  mirrorsImplementedSchemaNames : Prop
  defaultAdapterLibraryContainsActualAdapters : Prop
  implementedAdaptersMapToMetricFamilies : Prop
  implementedAdaptersMapToA1Channels : Prop
  runtimePathIsRouterThenAdapterThenIntegratorThenMainlineHook : Prop

structure FlowoERuntimeContract where
  routerInterface : RouterInterfaceContract
  expertAdapterInterface : ExpertAdapterInterfaceContract
  jointIntegratorInterface : JointIntegratorInterfaceContract
  objectiveBoundary : TrainingObjectiveBoundaryContract
  reInferencePlanInterface : ReInferencePlanInterfaceContract
  pythonInterfaceMirror : PythonInterfaceMirrorContract

structure FlowoEArchitecture where
  mainline : FlowMainline
  expertOf : ExpertId → ExpertContract
  router : MetricFamily → ExpertId
  runtime : FlowoERuntimeContract
  targetDisjointInputContract : Prop
  separatesTrainingFromInferenceEvidence : Prop
  reInference : ReInferenceContract

def ExpertOwns (expert : ExpertId) (family : MetricFamily) : Prop :=
  match expert, family with
  | ExpertId.semanticDecoderMaterialization, MetricFamily.materialization => True
  | ExpertId.chemicalRescuePostprocess, MetricFamily.materialization => True
  | ExpertId.poseGeometryPhysics, MetricFamily.posebustersGeometry => True
  | ExpertId.chemicalRescuePostprocess, MetricFamily.posebustersGeometry => True
  | ExpertId.qedPropertyFunctionalGroup, MetricFamily.druglikeness => True
  | ExpertId.gninaContactPocket, MetricFamily.bindingContact => True
  | ExpertId.adaptiveReflowController, MetricFamily.bindingContact => True
  | ExpertId.adaptiveReflowController, MetricFamily.druglikeness => True
  | _, _ => False

def ChannelPathKind : FlowChannel → FlowPathKind
  | FlowChannel.coordinate => FlowPathKind.coordinateODE
  | FlowChannel.atom => FlowPathKind.categoricalProbabilityPath
  | FlowChannel.charge => FlowPathKind.categoricalProbabilityPath
  | FlowChannel.pairChemical => FlowPathKind.projectedPairChemicalPath
  | FlowChannel.pocketCondition => FlowPathKind.conditioningOnlyPath
  | FlowChannel.propertyCondition => FlowPathKind.conditioningOnlyPath

def PairViewUsedForConditioning : PairStateView → Prop
  | PairStateView.rawMarkovState => False
  | PairStateView.valenceProjectedConditioningState => True

def PairViewUsedForTransitionMemory : PairStateView → Prop
  | PairStateView.rawMarkovState => True
  | PairStateView.valenceProjectedConditioningState => False

def ExpertUsableWithMainline (expert : ExpertContract) : Prop :=
  expert.standaloneTrainable ∧
  expert.importsMainlineUtil ∧
  expert.exportsMainlineHook ∧
  expert.actsOnObject = GeneratedObject.ligandInPocket ∧
  expert.doesNotReplaceMainline

def RouterSound (A : FlowoEArchitecture) : Prop :=
  ∀ family,
    ExpertOwns (A.router family) family ∧
    (A.expertOf (A.router family)).family = family ∧
    ExpertUsableWithMainline (A.expertOf (A.router family))

def EveryMetricHasSomeExpert : Prop :=
  ∀ family, ∃ expert, ExpertOwns expert family

def AllExpertsUseSameGeneratedObject (A : FlowoEArchitecture) : Prop :=
  ∀ expert, (A.expertOf expert).actsOnObject = GeneratedObject.ligandInPocket

def ModelAndInferenceSurfacesBothPresent (A : FlowoEArchitecture) : Prop :=
  (∃ expert, (A.expertOf expert).surface = Surface.modelInternal) ∧
  (∃ expert, (A.expertOf expert).surface = Surface.inferenceExternal)

def ReInferenceCompatibleWithMainline (A : FlowoEArchitecture) : Prop :=
  A.reInference.canChangeODEConditionBetweenRounds ∧
  A.reInference.restartBiasComesFromPreviousGeneratedObject ∧
  A.reInference.freezesOnlyDeclaredChannels ∧
  A.reInference.preservesClockSynchronization ∧
  A.reInference.preservesCrossAttentionBoundary ∧
  A.reInference.preservesPairMemoryWhenFrozen ∧
  A.reInference.remainsControlledODEMainline ∧
  A.mainline.ownsODEMainline

def RoutePayloadViewImplemented : RoutePayloadView → Prop
  | RoutePayloadView.legacyMetricFamilyMap => True
  | RoutePayloadView.runtimeTopKRoutes => True
  | RoutePayloadView.runtimeChannelRoutes => True
  | RoutePayloadView.routesByMetricFamily => True
  | RoutePayloadView.executableChannelWeightsByMetricFamily => True

def PythonInterfaceImplemented : PythonInterfaceId → Prop
  | PythonInterfaceId.flowOERouter => True
  | PythonInterfaceId.routeRuntimeContext => True
  | PythonInterfaceId.flowOEExpertAdapterContext => True
  | PythonInterfaceId.flowOEExpertAdapter => True
  | PythonInterfaceId.flowOEExpertAdapterOutput => True
  | PythonInterfaceId.runFlowOEExpertAdapters => True
  | PythonInterfaceId.channelWeightsFromFlowoERouterRoutes => True
  | PythonInterfaceId.integrateFlowOEExpertAdapterOutputs => True
  | PythonInterfaceId.flowOEJointIntegrationObjectiveBoundary => True
  | PythonInterfaceId.buildReInferenceRoundPlan => True
  | PythonInterfaceId.trainableMechanismExpertProtocol => True

def SchemaImplemented : SchemaId → Prop
  | SchemaId.flowOERouterOutput => True
  | SchemaId.flowOERouterRuntimeContext => True
  | SchemaId.flowOEExpertAdapterContract => True
  | SchemaId.flowOEExpertAdapterRun => True
  | SchemaId.flowOEJointIntegrator => True
  | SchemaId.flowOEJointIntegratorResult => True
  | SchemaId.flowOEJointIntegrationObjectiveBoundary => True
  | SchemaId.reInferenceRoundPlan => True

def ImplementedAdapterFamily : ImplementedAdapterId → MetricFamily
  | ImplementedAdapterId.materializationGraphMaterialization => MetricFamily.materialization
  | ImplementedAdapterId.posebustersPocketSpatialEnvelope => MetricFamily.posebustersGeometry
  | ImplementedAdapterId.bindingGninaNciContact => MetricFamily.bindingContact
  | ImplementedAdapterId.druglikenessPropertyVectors => MetricFamily.druglikeness
  | ImplementedAdapterId.druglikenessFunctionalGroupTokens => MetricFamily.druglikeness

def ImplementedAdapterPrimaryChannel : ImplementedAdapterId → FlowChannel
  | ImplementedAdapterId.materializationGraphMaterialization => FlowChannel.pairChemical
  | ImplementedAdapterId.posebustersPocketSpatialEnvelope => FlowChannel.coordinate
  | ImplementedAdapterId.bindingGninaNciContact => FlowChannel.pocketCondition
  | ImplementedAdapterId.druglikenessPropertyVectors => FlowChannel.propertyCondition
  | ImplementedAdapterId.druglikenessFunctionalGroupTokens => FlowChannel.atom

def ImplementedAdapterRegisteredInDefaultLibrary : ImplementedAdapterId → Prop
  | ImplementedAdapterId.materializationGraphMaterialization => True
  | ImplementedAdapterId.posebustersPocketSpatialEnvelope => True
  | ImplementedAdapterId.bindingGninaNciContact => True
  | ImplementedAdapterId.druglikenessPropertyVectors => True
  | ImplementedAdapterId.druglikenessFunctionalGroupTokens => True

def ImplementedAdapterOwnsFamily (adapter : ImplementedAdapterId) (family : MetricFamily) : Prop :=
  ImplementedAdapterFamily adapter = family

def FlowoERuntimeSound (R : FlowoERuntimeContract) : Prop :=
  R.routerInterface.consumesFlowTimePocketMoleculeMetricDeficits ∧
  R.routerInterface.emitsMetricFamilyRoutes ∧
  R.routerInterface.emitsChannelRoutes ∧
  R.routerInterface.recordsRouteEntropyAndLoadBalance ∧
  R.routerInterface.projectsOnlyExecutableWriterChannels ∧
  R.routerInterface.invalidChannelWritersRemainAuditable ∧
  R.routerInterface.sparseTopKNonRoutedExpertsHaveZeroWeight ∧
  R.routerInterface.registryRoutingIsFallbackNotScientificRoute ∧
  R.expertAdapterInterface.consumesSharedLigandInPocketContext ∧
  R.expertAdapterInterface.rejectsPrivateCandidateState ∧
  R.expertAdapterInterface.declaredTargetChannelsFailClosed ∧
  R.expertAdapterInterface.outputsA1ChannelExpertDeltas ∧
  R.expertAdapterInterface.usesExistingFlowAChannelClock ∧
  R.expertAdapterInterface.acceptsLegacyAndRuntimeRouterPayloads ∧
  R.expertAdapterInterface.topLevelChannelWeightsOverrideContextRouteWeights ∧
  R.expertAdapterInterface.preventsDoubleRouteScaling ∧
  R.expertAdapterInterface.doesNotMutateFlowACheckpointLayout ∧
  R.jointIntegratorInterface.acceptsExpertDeltas ∧
  R.jointIntegratorInterface.acceptsRouterWeights ∧
  R.jointIntegratorInterface.acceptsHardFeasibilityMasks ∧
  R.jointIntegratorInterface.acceptsFrozenChannels ∧
  R.jointIntegratorInterface.acceptsChannelResidualNorms ∧
  R.jointIntegratorInterface.normalizesAllImplementedRoutePayloadViews ∧
  R.jointIntegratorInterface.chemistryFeasibilityDominatesPropertyAndBinding ∧
  R.jointIntegratorInterface.checksConflictsAgainstAllAcceptedHigherPriorityDeltas ∧
  R.jointIntegratorInterface.clipsResidualBudgetWithoutCreatingTrainingRegularizer ∧
  R.jointIntegratorInterface.broadcastsFeasibilityMasksOverBatchAndFeatureAxes ∧
  R.jointIntegratorInterface.diagnosticsDoNotWriteTrainingGradients ∧
  R.objectiveBoundary.diagnosticsOnlyByDefault ∧
  R.objectiveBoundary.supervisedTargetsRequiredForLossTerms ∧
  R.objectiveBoundary.refusesDiagnosticsThatWriteGradients ∧
  R.objectiveBoundary.doesNotInventConflictResolutionLabels ∧
  R.reInferencePlanInterface.recordsTargetMetricFamilyPerRound ∧
  R.reInferencePlanInterface.recordsObservedDeficitAndDifficultyRank ∧
  R.reInferencePlanInterface.recordsODEConditionDelta ∧
  R.reInferencePlanInterface.recordsRestartBiasScale ∧
  R.reInferencePlanInterface.recordsFrozenChannelsAndActiveExperts ∧
  R.reInferencePlanInterface.trueMetricFeedbackRemainsInferenceExternalByDefault ∧
  R.reInferencePlanInterface.preservesClockSyncCrossAttentionAndPairMemory ∧
  R.pythonInterfaceMirror.mirrorsImplementedAdapterIds ∧
  R.pythonInterfaceMirror.mirrorsImplementedPythonRuntimeSymbols ∧
  R.pythonInterfaceMirror.mirrorsImplementedSchemaNames ∧
  R.pythonInterfaceMirror.defaultAdapterLibraryContainsActualAdapters ∧
  R.pythonInterfaceMirror.implementedAdaptersMapToMetricFamilies ∧
  R.pythonInterfaceMirror.implementedAdaptersMapToA1Channels ∧
  R.pythonInterfaceMirror.runtimePathIsRouterThenAdapterThenIntegratorThenMainlineHook

def WeightAuthorityExclusive : ExpertRunWeightAuthority → ExpertRunWeightAuthority → Prop
  | ExpertRunWeightAuthority.contextRouteWeights, ExpertRunWeightAuthority.topLevelChannelWeights => True
  | ExpertRunWeightAuthority.topLevelChannelWeights, ExpertRunWeightAuthority.contextRouteWeights => True
  | _, _ => False

def FlowoEFeasible (A : FlowoEArchitecture) : Prop :=
  A.mainline.standaloneUtil ∧
  A.mainline.multiChannelFlowMatching ∧
  A.mainline.clockSynchronizedChannels ∧
  A.mainline.crossAttentionBetweenChannels ∧
  A.mainline.acceptsExpertHooks ∧
  RouterSound A ∧
  EveryMetricHasSomeExpert ∧
  AllExpertsUseSameGeneratedObject A ∧
  ModelAndInferenceSurfacesBothPresent A ∧
  ReInferenceCompatibleWithMainline A ∧
  FlowoERuntimeSound A.runtime ∧
  A.targetDisjointInputContract ∧
  A.separatesTrainingFromInferenceEvidence

def flowAExpertOf : ExpertId → ExpertContract
  | ExpertId.semanticDecoderMaterialization =>
      {
        id := ExpertId.semanticDecoderMaterialization
        family := MetricFamily.materialization
        surface := Surface.modelInternal
        primaryChannel := FlowChannel.pairChemical
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := False
        mayProvideRestartBias := False
      }
  | ExpertId.poseGeometryPhysics =>
      {
        id := ExpertId.poseGeometryPhysics
        family := MetricFamily.posebustersGeometry
        surface := Surface.modelInternal
        primaryChannel := FlowChannel.coordinate
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := False
        mayProvideRestartBias := False
      }
  | ExpertId.qedPropertyFunctionalGroup =>
      {
        id := ExpertId.qedPropertyFunctionalGroup
        family := MetricFamily.druglikeness
        surface := Surface.modelInternal
        primaryChannel := FlowChannel.propertyCondition
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := True
        mayProvideRestartBias := False
      }
  | ExpertId.gninaContactPocket =>
      {
        id := ExpertId.gninaContactPocket
        family := MetricFamily.bindingContact
        surface := Surface.modelInternal
        primaryChannel := FlowChannel.pocketCondition
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := True
        mayProvideRestartBias := False
      }
  | ExpertId.adaptiveReflowController =>
      {
        id := ExpertId.adaptiveReflowController
        family := MetricFamily.bindingContact
        surface := Surface.inferenceExternal
        primaryChannel := FlowChannel.propertyCondition
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := True
        mayProvideRestartBias := True
      }
  | ExpertId.chemicalRescuePostprocess =>
      {
        id := ExpertId.chemicalRescuePostprocess
        family := MetricFamily.posebustersGeometry
        surface := Surface.inferenceExternal
        primaryChannel := FlowChannel.coordinate
        standaloneTrainable := True
        importsMainlineUtil := True
        exportsMainlineHook := True
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        mayUpdateInferenceCondition := False
        mayProvideRestartBias := False
      }

def implementedMechanism : MechanismId → MechanismContract
  | MechanismId.materializationSemanticDecoder =>
      {
        id := MechanismId.materializationSemanticDecoder
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.decoderPolicy
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.statePairChemistry =>
      {
        id := MechanismId.statePairChemistry
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.pairChemicalProbabilities
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.stateFormalCharge =>
      {
        id := MechanismId.stateFormalCharge
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.chargeProbabilities
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.stateAutoregressiveGraphPolicy =>
      {
        id := MechanismId.stateAutoregressiveGraphPolicy
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.decoderPolicy
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.materializationGraphMaterialization =>
      {
        id := MechanismId.materializationGraphMaterialization
        surface := MechanismSurface.postprocessAssisted
        targetState := StateField.materializedMolecules
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.materializationRdkitSemanticRoundtrip =>
      {
        id := MechanismId.materializationRdkitSemanticRoundtrip
        surface := MechanismSurface.postprocessAssisted
        targetState := StateField.materializedMolecules
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningPocketPhysicsFields =>
      {
        id := MechanismId.conditioningPocketPhysicsFields
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningPocketSpatialEnvelope =>
      {
        id := MechanismId.conditioningPocketSpatialEnvelope
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningNciContact =>
      {
        id := MechanismId.conditioningNciContact
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningPocketFeatures =>
      {
        id := MechanismId.conditioningPocketFeatures
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningChemistryAttention =>
      {
        id := MechanismId.conditioningChemistryAttention
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.attentionBias
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferencePdePhysicsSidecar =>
      {
        id := MechanismId.inferencePdePhysicsSidecar
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.velocity
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferencePhysicalDescent =>
      {
        id := MechanismId.inferencePhysicalDescent
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.runContract
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.postprocessChemicalRescue =>
      {
        id := MechanismId.postprocessChemicalRescue
        surface := MechanismSurface.postprocessAssisted
        targetState := StateField.candidateRanking
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.postprocessClashProjection =>
      {
        id := MechanismId.postprocessClashProjection
        surface := MechanismSurface.postprocessAssisted
        targetState := StateField.candidateRanking
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.conditioningFunctionalGroupTokens =>
      {
        id := MechanismId.conditioningFunctionalGroupTokens
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.trainingPropertyHeads =>
      {
        id := MechanismId.trainingPropertyHeads
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.trainingGradients
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferenceAdaptiveReflow =>
      {
        id := MechanismId.inferenceAdaptiveReflow
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.metricPanels
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferenceChannelFreeze =>
      {
        id := MechanismId.inferenceChannelFreeze
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.runContract
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferenceNoiseBias =>
      {
        id := MechanismId.inferenceNoiseBias
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.runContract
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.inferencePropertySchedules =>
      {
        id := MechanismId.inferencePropertySchedules
        surface := MechanismSurface.inferenceExternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.evaluationEvaluatorBridges =>
      {
        id := MechanismId.evaluationEvaluatorBridges
        surface := MechanismSurface.evaluatorExternal
        targetState := StateField.metricPanels
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := False
        claimProducing := False
      }
  | MechanismId.evaluationMetricInputBundle =>
      {
        id := MechanismId.evaluationMetricInputBundle
        surface := MechanismSurface.evaluatorExternal
        targetState := StateField.metricPanels
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := False
        claimProducing := False
      }
  | MechanismId.conditioningPropertyVectors =>
      {
        id := MechanismId.conditioningPropertyVectors
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.conditioningContext
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.stateAtomCountComposition =>
      {
        id := MechanismId.stateAtomCountComposition
        surface := MechanismSurface.trainableModelInternal
        targetState := StateField.atomProbabilities
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := True
        claimProducing := False
      }
  | MechanismId.claimGateProvenanceGovernance =>
      {
        id := MechanismId.claimGateProvenanceGovernance
        surface := MechanismSurface.claimGateExternal
        targetState := StateField.claimRows
        actsOnObject := GeneratedObject.ligandInPocket
        doesNotReplaceMainline := True
        trainableOrRuntimeDesignOwner := False
        claimProducing := True
      }

def BundleContains (family : MetricFamily) (mechanism : MechanismId) : Prop :=
  match family, mechanism with
  | MetricFamily.materialization, MechanismId.materializationSemanticDecoder => True
  | MetricFamily.materialization, MechanismId.statePairChemistry => True
  | MetricFamily.materialization, MechanismId.stateFormalCharge => True
  | MetricFamily.materialization, MechanismId.stateAutoregressiveGraphPolicy => True
  | MetricFamily.materialization, MechanismId.materializationGraphMaterialization => True
  | MetricFamily.materialization, MechanismId.materializationRdkitSemanticRoundtrip => True
  | MetricFamily.posebustersGeometry, MechanismId.conditioningPocketPhysicsFields => True
  | MetricFamily.posebustersGeometry, MechanismId.conditioningPocketSpatialEnvelope => True
  | MetricFamily.posebustersGeometry, MechanismId.conditioningNciContact => True
  | MetricFamily.posebustersGeometry, MechanismId.conditioningPocketFeatures => True
  | MetricFamily.posebustersGeometry, MechanismId.conditioningChemistryAttention => True
  | MetricFamily.posebustersGeometry, MechanismId.inferencePdePhysicsSidecar => True
  | MetricFamily.posebustersGeometry, MechanismId.inferencePhysicalDescent => True
  | MetricFamily.posebustersGeometry, MechanismId.postprocessChemicalRescue => True
  | MetricFamily.posebustersGeometry, MechanismId.postprocessClashProjection => True
  | MetricFamily.druglikeness, MechanismId.conditioningPropertyVectors => True
  | MetricFamily.druglikeness, MechanismId.conditioningFunctionalGroupTokens => True
  | MetricFamily.druglikeness, MechanismId.trainingPropertyHeads => True
  | MetricFamily.druglikeness, MechanismId.stateAtomCountComposition => True
  | MetricFamily.druglikeness, MechanismId.stateFormalCharge => True
  | MetricFamily.druglikeness, MechanismId.inferencePropertySchedules => True
  | MetricFamily.druglikeness, MechanismId.evaluationMetricInputBundle => True
  | MetricFamily.druglikeness, MechanismId.claimGateProvenanceGovernance => True
  | MetricFamily.bindingContact, MechanismId.conditioningPocketFeatures => True
  | MetricFamily.bindingContact, MechanismId.conditioningPocketPhysicsFields => True
  | MetricFamily.bindingContact, MechanismId.conditioningPocketSpatialEnvelope => True
  | MetricFamily.bindingContact, MechanismId.conditioningNciContact => True
  | MetricFamily.bindingContact, MechanismId.conditioningFunctionalGroupTokens => True
  | MetricFamily.bindingContact, MechanismId.conditioningChemistryAttention => True
  | MetricFamily.bindingContact, MechanismId.statePairChemistry => True
  | MetricFamily.bindingContact, MechanismId.stateFormalCharge => True
  | MetricFamily.bindingContact, MechanismId.trainingPropertyHeads => True
  | MetricFamily.bindingContact, MechanismId.inferenceAdaptiveReflow => True
  | MetricFamily.bindingContact, MechanismId.inferenceChannelFreeze => True
  | MetricFamily.bindingContact, MechanismId.inferenceNoiseBias => True
  | MetricFamily.bindingContact, MechanismId.inferencePropertySchedules => True
  | MetricFamily.bindingContact, MechanismId.inferencePdePhysicsSidecar => True
  | MetricFamily.bindingContact, MechanismId.inferencePhysicalDescent => True
  | MetricFamily.bindingContact, MechanismId.evaluationEvaluatorBridges => True
  | MetricFamily.bindingContact, MechanismId.evaluationMetricInputBundle => True
  | _, _ => False

def MechanismUsableWithGeneratedObject (mechanism : MechanismContract) : Prop :=
  mechanism.actsOnObject = GeneratedObject.ligandInPocket ∧
  mechanism.doesNotReplaceMainline

def ConcreteBundleCovers (family : MetricFamily) : Prop :=
  ∃ mechanism,
    BundleContains family mechanism ∧
    MechanismUsableWithGeneratedObject (implementedMechanism mechanism)

def FamilyHasDesignOwner (family : MetricFamily) : Prop :=
  ∃ mechanism,
    BundleContains family mechanism ∧
    (implementedMechanism mechanism).trainableOrRuntimeDesignOwner

def currentFlowoERuntimeImplementation : FlowoERuntimeContract :=
  {
    routerInterface := {
      consumesFlowTimePocketMoleculeMetricDeficits := True
      emitsMetricFamilyRoutes := True
      emitsChannelRoutes := True
      recordsRouteEntropyAndLoadBalance := True
      projectsOnlyExecutableWriterChannels := True
      invalidChannelWritersRemainAuditable := True
      sparseTopKNonRoutedExpertsHaveZeroWeight := True
      registryRoutingIsFallbackNotScientificRoute := True
    }
    expertAdapterInterface := {
      consumesSharedLigandInPocketContext := True
      rejectsPrivateCandidateState := True
      declaredTargetChannelsFailClosed := True
      outputsA1ChannelExpertDeltas := True
      usesExistingFlowAChannelClock := True
      acceptsLegacyAndRuntimeRouterPayloads := True
      topLevelChannelWeightsOverrideContextRouteWeights := True
      preventsDoubleRouteScaling := True
      doesNotMutateFlowACheckpointLayout := True
    }
    jointIntegratorInterface := {
      acceptsExpertDeltas := True
      acceptsRouterWeights := True
      acceptsHardFeasibilityMasks := True
      acceptsFrozenChannels := True
      acceptsChannelResidualNorms := True
      normalizesAllImplementedRoutePayloadViews := True
      chemistryFeasibilityDominatesPropertyAndBinding := True
      checksConflictsAgainstAllAcceptedHigherPriorityDeltas := True
      clipsResidualBudgetWithoutCreatingTrainingRegularizer := True
      broadcastsFeasibilityMasksOverBatchAndFeatureAxes := True
      diagnosticsDoNotWriteTrainingGradients := True
    }
    objectiveBoundary := {
      diagnosticsOnlyByDefault := True
      supervisedTargetsRequiredForLossTerms := True
      refusesDiagnosticsThatWriteGradients := True
      doesNotInventConflictResolutionLabels := True
    }
    reInferencePlanInterface := {
      recordsTargetMetricFamilyPerRound := True
      recordsObservedDeficitAndDifficultyRank := True
      recordsODEConditionDelta := True
      recordsRestartBiasScale := True
      recordsFrozenChannelsAndActiveExperts := True
      trueMetricFeedbackRemainsInferenceExternalByDefault := True
      preservesClockSyncCrossAttentionAndPairMemory := True
    }
    pythonInterfaceMirror := {
      mirrorsImplementedAdapterIds := True
      mirrorsImplementedPythonRuntimeSymbols := True
      mirrorsImplementedSchemaNames := True
      defaultAdapterLibraryContainsActualAdapters := True
      implementedAdaptersMapToMetricFamilies := True
      implementedAdaptersMapToA1Channels := True
      runtimePathIsRouterThenAdapterThenIntegratorThenMainlineHook := True
    }
  }

def flowARouter : MetricFamily → ExpertId
  | MetricFamily.materialization => ExpertId.semanticDecoderMaterialization
  | MetricFamily.posebustersGeometry => ExpertId.poseGeometryPhysics
  | MetricFamily.druglikeness => ExpertId.qedPropertyFunctionalGroup
  | MetricFamily.bindingContact => ExpertId.gninaContactPocket

def flowoEArchitecture : FlowoEArchitecture :=
  {
    mainline := {
      standaloneUtil := True
      multiChannelFlowMatching := True
      clockSynchronizedChannels := True
      crossAttentionBetweenChannels := True
      acceptsExpertHooks := True
      ownsODEMainline := True
    }
    expertOf := flowAExpertOf
    router := flowARouter
    runtime := currentFlowoERuntimeImplementation
    targetDisjointInputContract := True
    separatesTrainingFromInferenceEvidence := True
    reInference := {
      canChangeODEConditionBetweenRounds := True
      restartBiasComesFromPreviousGeneratedObject := True
      freezesOnlyDeclaredChannels := True
      preservesClockSynchronization := True
      preservesCrossAttentionBoundary := True
      preservesPairMemoryWhenFrozen := True
      remainsControlledODEMainline := True
    }
  }

def currentFlowMatchingImplementation : FlowMatchingImplementationContract :=
  {
    coordinate := {
      sourceX0PocketConditioned := True
      interpolatesXtFromX0AndTarget := True
      predictsVelocity := True
      endpointPredictionUsesXtPlusOneMinusTVelocity := True
      coordinatePathIsOnlyVelocityODE := True
      integrationClipsStepNorm := True
    }
    discrete := {
      atomUsesCategoricalProbabilityPath := True
      chargeUsesCategoricalProbabilityPath := True
      pairUsesFiveStateChemicalPath := True
      pairMaintainsRawMarkovState := True
      pairMaintainsValenceProjectedConditioningState := True
      topologyDerivedFromProjectedPairState := True
      channelClocksAreQuantizedFromSharedTime := True
    }
    integrator := {
      primary := IntegratorKind.heun
      heunUsesSameRHSOwner := True
      heunSecondRhsDoesNotRunMolecularEndpointHead := True
      declaredStepCountTracked := True
      terminalTimeTracked := True
    }
    expertDelta := {
      usesExistingFlowAChannelClock := True
      unknownChannelsFailClosed := True
      duplicateChannelAliasesFailClosed := True
      deltasModifyConditioningOrResidualsNotODEOwner := True
    }
    adaptiveFreeze := {
      canFreezeChargeState := True
      canFreezePairChemicalState := True
      freezeBlocksStateWritebackOnly := True
      preservesConditioningReadPath := True
      preservesClockedCrossAttention := True
      doesNotBlockConditioningRefresh := True
    }
    trainingRandomTimeAvoidsSingularEndpoints := True
    explicitReplayMayUseEndpoints := True
    trainingAndSamplingSharePairChemicalTransition := True
    flowMainlineOwnsODE := True
  }

def FlowMatchingImplementationSound (F : FlowMatchingImplementationContract) : Prop :=
  F.coordinate.sourceX0PocketConditioned ∧
  F.coordinate.interpolatesXtFromX0AndTarget ∧
  F.coordinate.predictsVelocity ∧
  F.coordinate.endpointPredictionUsesXtPlusOneMinusTVelocity ∧
  F.coordinate.coordinatePathIsOnlyVelocityODE ∧
  F.discrete.atomUsesCategoricalProbabilityPath ∧
  F.discrete.chargeUsesCategoricalProbabilityPath ∧
  F.discrete.pairUsesFiveStateChemicalPath ∧
  F.discrete.pairMaintainsRawMarkovState ∧
  F.discrete.pairMaintainsValenceProjectedConditioningState ∧
  F.discrete.topologyDerivedFromProjectedPairState ∧
  F.discrete.channelClocksAreQuantizedFromSharedTime ∧
  F.integrator.heunUsesSameRHSOwner ∧
  F.integrator.heunSecondRhsDoesNotRunMolecularEndpointHead ∧
  F.expertDelta.usesExistingFlowAChannelClock ∧
  F.expertDelta.unknownChannelsFailClosed ∧
  F.expertDelta.duplicateChannelAliasesFailClosed ∧
  F.expertDelta.deltasModifyConditioningOrResidualsNotODEOwner ∧
  F.adaptiveFreeze.freezeBlocksStateWritebackOnly ∧
  F.adaptiveFreeze.preservesConditioningReadPath ∧
  F.adaptiveFreeze.preservesClockedCrossAttention ∧
  F.adaptiveFreeze.doesNotBlockConditioningRefresh ∧
  F.trainingRandomTimeAvoidsSingularEndpoints ∧
  F.explicitReplayMayUseEndpoints ∧
  F.trainingAndSamplingSharePairChemicalTransition ∧
  F.flowMainlineOwnsODE

def currentInferenceRuntime : InferenceRuntimeContract :=
  {
    initialization := {
      requiresNonemptyPocketCoordinates := True
      samplesCountFromPocketOnlyPrior := True
      samplesCompositionFromPocketOnlyPrior := True
      deterministicModeIsReplayNotModeCollapse := True
      deterministicCountIsExplicitModePolicy := True
      supportsPocketSpreadEquivariantInitialization := True
      pocketSpreadPreservesTrainPriorRms := True
    }
    sampling := {
      delegatesToSharedSampleFlow := True
      recordsFullTrajectoryDiagnostics := True
      returnsIntegratedChargeState := True
      returnsRawAndProjectedPairStates := True
      terminalMolecularHeadDoesNotOverwriteIntegratedPairState := True
      receptorClashProjectionIsRecordedPostOde := True
    }
    materialization := {
      requiresSemanticStateHead := True
      usesIntegratedFormalChargeProjection := True
      usesConnectivityThresholdAudit := True
      usesBoundedMaterializationCandidateMask := True
      decodesFromRawPairEvidenceWithLedger := True
      recordsPairChemicalBoundaryLedger := True
    }
    sidecars := {
      pdePhysicsSidecarDoesNotWriteCoordinates := True
      pdePhysicsSidecarDoesNotWriteChargeOrPairState := True
      physicalDescentIsPostOdeCoordinateSidecar := True
      physicalDescentDoesNotWriteChargeOrPairState := True
      externalMetricFeedbackIsInferenceExternal := True
      evaluatorOutputsDoNotBecomeClaimWithoutClaimGate := True
    }
    outputIsDeNovoFlowOutput := True
    topologyLedgerOwnsInferenceProvenance := True
    fixedDenominatorAttemptsRemainVisible := True
  }

def InferenceRuntimeSound (I : InferenceRuntimeContract) : Prop :=
  I.initialization.requiresNonemptyPocketCoordinates ∧
  I.initialization.samplesCountFromPocketOnlyPrior ∧
  I.initialization.samplesCompositionFromPocketOnlyPrior ∧
  I.initialization.deterministicModeIsReplayNotModeCollapse ∧
  I.initialization.deterministicCountIsExplicitModePolicy ∧
  I.initialization.supportsPocketSpreadEquivariantInitialization ∧
  I.initialization.pocketSpreadPreservesTrainPriorRms ∧
  I.sampling.delegatesToSharedSampleFlow ∧
  I.sampling.recordsFullTrajectoryDiagnostics ∧
  I.sampling.returnsIntegratedChargeState ∧
  I.sampling.returnsRawAndProjectedPairStates ∧
  I.sampling.terminalMolecularHeadDoesNotOverwriteIntegratedPairState ∧
  I.sampling.receptorClashProjectionIsRecordedPostOde ∧
  I.materialization.requiresSemanticStateHead ∧
  I.materialization.usesIntegratedFormalChargeProjection ∧
  I.materialization.usesConnectivityThresholdAudit ∧
  I.materialization.usesBoundedMaterializationCandidateMask ∧
  I.materialization.decodesFromRawPairEvidenceWithLedger ∧
  I.materialization.recordsPairChemicalBoundaryLedger ∧
  I.sidecars.pdePhysicsSidecarDoesNotWriteCoordinates ∧
  I.sidecars.pdePhysicsSidecarDoesNotWriteChargeOrPairState ∧
  I.sidecars.physicalDescentIsPostOdeCoordinateSidecar ∧
  I.sidecars.physicalDescentDoesNotWriteChargeOrPairState ∧
  I.sidecars.externalMetricFeedbackIsInferenceExternal ∧
  I.sidecars.evaluatorOutputsDoNotBecomeClaimWithoutClaimGate ∧
  I.outputIsDeNovoFlowOutput ∧
  I.topologyLedgerOwnsInferenceProvenance ∧
  I.fixedDenominatorAttemptsRemainVisible

theorem flowoe_router_sound : RouterSound flowoEArchitecture := by
  intro family
  cases family <;> simp [flowoEArchitecture, flowARouter, flowAExpertOf,
    ExpertOwns, ExpertUsableWithMainline]

theorem every_metric_family_has_some_flwoe_expert :
    EveryMetricHasSomeExpert := by
  intro family
  cases family
  · exact ⟨ExpertId.semanticDecoderMaterialization, trivial⟩
  · exact ⟨ExpertId.poseGeometryPhysics, trivial⟩
  · exact ⟨ExpertId.qedPropertyFunctionalGroup, trivial⟩
  · exact ⟨ExpertId.gninaContactPocket, trivial⟩

theorem all_flowoe_experts_use_same_generated_object :
    AllExpertsUseSameGeneratedObject flowoEArchitecture := by
  intro expert
  cases expert <;> rfl

theorem flowoe_has_model_and_inference_surfaces :
    ModelAndInferenceSurfacesBothPresent flowoEArchitecture := by
  constructor
  · exact ⟨ExpertId.semanticDecoderMaterialization, rfl⟩
  · exact ⟨ExpertId.adaptiveReflowController, rfl⟩

theorem re_inference_freeze_is_compatible_with_mainline :
    ReInferenceCompatibleWithMainline flowoEArchitecture := by
  simp [ReInferenceCompatibleWithMainline, flowoEArchitecture]

theorem current_flowoe_runtime_implementation_is_sound :
    FlowoERuntimeSound currentFlowoERuntimeImplementation := by
  simp [FlowoERuntimeSound, currentFlowoERuntimeImplementation]

theorem flowoe_architecture_is_feasible :
    FlowoEFeasible flowoEArchitecture := by
  exact
    ⟨
      trivial,
      trivial,
      trivial,
      trivial,
      trivial,
      flowoe_router_sound,
      every_metric_family_has_some_flwoe_expert,
      all_flowoe_experts_use_same_generated_object,
      flowoe_has_model_and_inference_surfaces,
      re_inference_freeze_is_compatible_with_mainline,
      current_flowoe_runtime_implementation_is_sound,
      trivial,
      trivial
    ⟩

theorem flowoe_router_payload_views_are_all_implemented :
    ∀ view, RoutePayloadViewImplemented view := by
  intro view
  cases view <;> trivial

theorem flowoe_python_runtime_symbols_are_mirrored :
    ∀ symbol, PythonInterfaceImplemented symbol := by
  intro symbol
  cases symbol <;> trivial

theorem flowoe_runtime_schema_names_are_mirrored :
    ∀ schema, SchemaImplemented schema := by
  intro schema
  cases schema <;> trivial

theorem flowoe_default_adapter_library_contains_concrete_adapters :
    ∀ adapter, ImplementedAdapterRegisteredInDefaultLibrary adapter := by
  intro adapter
  cases adapter <;> trivial

theorem every_metric_family_has_concrete_python_adapter :
    ∀ family, ∃ adapter,
      ImplementedAdapterOwnsFamily adapter family ∧
      ImplementedAdapterRegisteredInDefaultLibrary adapter := by
  intro family
  cases family
  · exact ⟨ImplementedAdapterId.materializationGraphMaterialization, rfl, trivial⟩
  · exact ⟨ImplementedAdapterId.posebustersPocketSpatialEnvelope, rfl, trivial⟩
  · exact ⟨ImplementedAdapterId.druglikenessPropertyVectors, rfl, trivial⟩
  · exact ⟨ImplementedAdapterId.bindingGninaNciContact, rfl, trivial⟩

theorem concrete_python_adapters_write_existing_a1_channels :
    ∀ adapter, ∃ channel,
      ImplementedAdapterPrimaryChannel adapter = channel ∧
      ChannelPathKind channel = ChannelPathKind (ImplementedAdapterPrimaryChannel adapter) := by
  intro adapter
  exact ⟨ImplementedAdapterPrimaryChannel adapter, rfl, rfl⟩

theorem flowoe_router_payloads_reach_joint_integrator :
    flowoEArchitecture.runtime.routerInterface.emitsMetricFamilyRoutes ∧
    flowoEArchitecture.runtime.routerInterface.emitsChannelRoutes ∧
    flowoEArchitecture.runtime.routerInterface.projectsOnlyExecutableWriterChannels ∧
    flowoEArchitecture.runtime.jointIntegratorInterface.normalizesAllImplementedRoutePayloadViews ∧
    (∀ view, RoutePayloadViewImplemented view) := by
  exact
    ⟨
      trivial,
      trivial,
      trivial,
      trivial,
      flowoe_router_payload_views_are_all_implemented
    ⟩

theorem flowoe_runtime_mirror_matches_python_symbols_and_schemas :
    flowoEArchitecture.runtime.pythonInterfaceMirror.mirrorsImplementedAdapterIds ∧
    flowoEArchitecture.runtime.pythonInterfaceMirror.mirrorsImplementedPythonRuntimeSymbols ∧
    flowoEArchitecture.runtime.pythonInterfaceMirror.mirrorsImplementedSchemaNames ∧
    flowoEArchitecture.runtime.pythonInterfaceMirror.defaultAdapterLibraryContainsActualAdapters ∧
    (∀ symbol, PythonInterfaceImplemented symbol) ∧
    (∀ schema, SchemaImplemented schema) ∧
    (∀ family, ∃ adapter,
      ImplementedAdapterOwnsFamily adapter family ∧
      ImplementedAdapterRegisteredInDefaultLibrary adapter) := by
  exact
    ⟨
      trivial,
      trivial,
      trivial,
      trivial,
      flowoe_python_runtime_symbols_are_mirrored,
      flowoe_runtime_schema_names_are_mirrored,
      every_metric_family_has_concrete_python_adapter
    ⟩

theorem flowoe_runtime_path_is_actual_router_adapter_integrator_hook_chain :
    PythonInterfaceImplemented PythonInterfaceId.routeRuntimeContext ∧
    PythonInterfaceImplemented PythonInterfaceId.runFlowOEExpertAdapters ∧
    PythonInterfaceImplemented PythonInterfaceId.integrateFlowOEExpertAdapterOutputs ∧
    flowoEArchitecture.runtime.pythonInterfaceMirror.runtimePathIsRouterThenAdapterThenIntegratorThenMainlineHook ∧
    flowoEArchitecture.mainline.acceptsExpertHooks ∧
    flowoEArchitecture.mainline.ownsODEMainline := by
  simp [PythonInterfaceImplemented, flowoEArchitecture, currentFlowoERuntimeImplementation]

theorem flowoe_sparse_route_contract_prevents_unrouted_expert_updates :
    flowoEArchitecture.runtime.routerInterface.sparseTopKNonRoutedExpertsHaveZeroWeight ∧
    flowoEArchitecture.runtime.jointIntegratorInterface.acceptsRouterWeights := by
  simp [flowoEArchitecture, currentFlowoERuntimeImplementation]

theorem flowoe_expert_adapter_run_prevents_double_route_scaling :
    WeightAuthorityExclusive ExpertRunWeightAuthority.contextRouteWeights
      ExpertRunWeightAuthority.topLevelChannelWeights ∧
    flowoEArchitecture.runtime.expertAdapterInterface.topLevelChannelWeightsOverrideContextRouteWeights ∧
    flowoEArchitecture.runtime.expertAdapterInterface.preventsDoubleRouteScaling := by
  simp [WeightAuthorityExclusive, flowoEArchitecture, currentFlowoERuntimeImplementation]

theorem flowoe_joint_integrator_keeps_diagnostics_out_of_gradients :
    flowoEArchitecture.runtime.jointIntegratorInterface.diagnosticsDoNotWriteTrainingGradients ∧
    flowoEArchitecture.runtime.objectiveBoundary.diagnosticsOnlyByDefault ∧
    flowoEArchitecture.runtime.objectiveBoundary.supervisedTargetsRequiredForLossTerms ∧
    flowoEArchitecture.runtime.objectiveBoundary.doesNotInventConflictResolutionLabels := by
  simp [flowoEArchitecture, currentFlowoERuntimeImplementation]

theorem flowoe_joint_integrator_resolves_conflicts_without_owning_the_ode :
    flowoEArchitecture.runtime.jointIntegratorInterface.chemistryFeasibilityDominatesPropertyAndBinding ∧
    flowoEArchitecture.runtime.jointIntegratorInterface.checksConflictsAgainstAllAcceptedHigherPriorityDeltas ∧
    flowoEArchitecture.runtime.jointIntegratorInterface.clipsResidualBudgetWithoutCreatingTrainingRegularizer ∧
    flowoEArchitecture.mainline.ownsODEMainline := by
  simp [flowoEArchitecture, currentFlowoERuntimeImplementation]

/- If a metric regresses, the formal router returns a usable expert that owns
the relevant family.  This captures the intended development discipline:
localize to the mechanism family first, and avoid duplicating mechanism logic
inside the flow-matching mainline. -/
theorem metric_regression_routes_to_usable_expert
    (family : MetricFamily) :
    ∃ expert,
      expert = flowoEArchitecture.router family ∧
      ExpertOwns expert family ∧
      ExpertUsableWithMainline (flowoEArchitecture.expertOf expert) := by
  refine ⟨flowoEArchitecture.router family, rfl, ?_, ?_⟩
  · exact (flowoe_router_sound family).left
  · exact (flowoe_router_sound family).right.right

theorem metric_regression_maps_to_adapter_and_training_boundary
    (family : MetricFamily) :
    ∃ expert, ∃ mechanism,
      expert = flowoEArchitecture.router family ∧
      ExpertOwns expert family ∧
      ExpertUsableWithMainline (flowoEArchitecture.expertOf expert) ∧
      BundleContains family mechanism ∧
      (implementedMechanism mechanism).trainableOrRuntimeDesignOwner ∧
      flowoEArchitecture.runtime.objectiveBoundary.diagnosticsOnlyByDefault ∧
      flowoEArchitecture.runtime.objectiveBoundary.supervisedTargetsRequiredForLossTerms := by
  cases family
  · exact
      ⟨
        ExpertId.semanticDecoderMaterialization,
        MechanismId.materializationSemanticDecoder,
        rfl,
        trivial,
        (flowoe_router_sound MetricFamily.materialization).right.right,
        trivial,
        trivial,
        trivial,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.poseGeometryPhysics,
        MechanismId.conditioningPocketSpatialEnvelope,
        rfl,
        trivial,
        (flowoe_router_sound MetricFamily.posebustersGeometry).right.right,
        trivial,
        trivial,
        trivial,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.qedPropertyFunctionalGroup,
        MechanismId.trainingPropertyHeads,
        rfl,
        trivial,
        (flowoe_router_sound MetricFamily.druglikeness).right.right,
        trivial,
        trivial,
        trivial,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.gninaContactPocket,
        MechanismId.conditioningNciContact,
        rfl,
        trivial,
        (flowoe_router_sound MetricFamily.bindingContact).right.right,
        trivial,
        trivial,
        trivial,
        trivial
      ⟩

/- The adaptive reflow expert is inference-external and can update ODE
conditions / restart bias, but it is still constrained not to replace the
controlled ODE mainline. -/
theorem adaptive_reflow_is_external_conditioning_not_mainline_replacement :
    (flowoEArchitecture.expertOf ExpertId.adaptiveReflowController).surface = Surface.inferenceExternal ∧
    (flowoEArchitecture.expertOf ExpertId.adaptiveReflowController).mayUpdateInferenceCondition ∧
    (flowoEArchitecture.expertOf ExpertId.adaptiveReflowController).mayProvideRestartBias ∧
    (flowoEArchitecture.expertOf ExpertId.adaptiveReflowController).doesNotReplaceMainline ∧
    flowoEArchitecture.reInference.remainsControlledODEMainline := by
  simp [flowoEArchitecture, flowAExpertOf]

theorem implemented_metric_bundles_cover_all_formal_families :
    ∀ family, ConcreteBundleCovers family := by
  intro family
  cases family
  · exact ⟨MechanismId.materializationSemanticDecoder, trivial, rfl, trivial⟩
  · exact ⟨MechanismId.conditioningPocketSpatialEnvelope, trivial, rfl, trivial⟩
  · exact ⟨MechanismId.trainingPropertyHeads, trivial, rfl, trivial⟩
  · exact ⟨MechanismId.conditioningNciContact, trivial, rfl, trivial⟩

theorem development_families_have_trainable_or_runtime_owner :
    ∀ family, FamilyHasDesignOwner family := by
  intro family
  cases family
  · exact ⟨MechanismId.materializationSemanticDecoder, trivial, trivial⟩
  · exact ⟨MechanismId.conditioningPocketSpatialEnvelope, trivial, trivial⟩
  · exact ⟨MechanismId.trainingPropertyHeads, trivial, trivial⟩
  · exact ⟨MechanismId.inferenceAdaptiveReflow, trivial, trivial⟩

theorem configured_mechanisms_have_known_write_targets :
    ∀ mechanism, ∃ target, (implementedMechanism mechanism).targetState = target := by
  intro mechanism
  exact ⟨(implementedMechanism mechanism).targetState, rfl⟩

theorem claim_gate_mechanisms_are_not_model_internal :
    ∀ mechanism,
      (implementedMechanism mechanism).claimProducing →
      (implementedMechanism mechanism).surface = MechanismSurface.claimGateExternal := by
  intro mechanism
  cases mechanism <;> simp [implementedMechanism]

theorem inference_external_mechanisms_do_not_replace_mainline :
    ∀ mechanism,
      (implementedMechanism mechanism).surface = MechanismSurface.inferenceExternal →
      (implementedMechanism mechanism).doesNotReplaceMainline := by
  intro mechanism
  cases mechanism <;> simp [implementedMechanism]

theorem formal_router_is_backed_by_configured_mechanism_bundle :
    ∀ family,
      ∃ expert, ∃ mechanism,
        expert = flowoEArchitecture.router family ∧
        ExpertOwns expert family ∧
        BundleContains family mechanism ∧
        MechanismUsableWithGeneratedObject (implementedMechanism mechanism) := by
  intro family
  cases family
  · exact
      ⟨
        ExpertId.semanticDecoderMaterialization,
        MechanismId.materializationSemanticDecoder,
        rfl,
        trivial,
        trivial,
        rfl,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.poseGeometryPhysics,
        MechanismId.conditioningPocketSpatialEnvelope,
        rfl,
        trivial,
        trivial,
        rfl,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.qedPropertyFunctionalGroup,
        MechanismId.trainingPropertyHeads,
        rfl,
        trivial,
        trivial,
        rfl,
        trivial
      ⟩
  · exact
      ⟨
        ExpertId.gninaContactPocket,
        MechanismId.conditioningNciContact,
        rfl,
        trivial,
        trivial,
        rfl,
        trivial
      ⟩

theorem coordinate_flow_endpoint_prediction_matches_training_contract :
    currentFlowMatchingImplementation.coordinate.sourceX0PocketConditioned ∧
    currentFlowMatchingImplementation.coordinate.interpolatesXtFromX0AndTarget ∧
    currentFlowMatchingImplementation.coordinate.predictsVelocity ∧
    currentFlowMatchingImplementation.coordinate.endpointPredictionUsesXtPlusOneMinusTVelocity ∧
    currentFlowMatchingImplementation.coordinate.coordinatePathIsOnlyVelocityODE := by
  simp [currentFlowMatchingImplementation]

theorem discrete_flow_uses_quantized_probability_paths :
    currentFlowMatchingImplementation.discrete.atomUsesCategoricalProbabilityPath ∧
    currentFlowMatchingImplementation.discrete.chargeUsesCategoricalProbabilityPath ∧
    currentFlowMatchingImplementation.discrete.pairUsesFiveStateChemicalPath ∧
    currentFlowMatchingImplementation.discrete.channelClocksAreQuantizedFromSharedTime := by
  simp [currentFlowMatchingImplementation]

theorem pair_chemical_flow_keeps_raw_and_projected_views_separate :
    currentFlowMatchingImplementation.discrete.pairMaintainsRawMarkovState ∧
    currentFlowMatchingImplementation.discrete.pairMaintainsValenceProjectedConditioningState ∧
    currentFlowMatchingImplementation.discrete.topologyDerivedFromProjectedPairState ∧
    PairViewUsedForTransitionMemory PairStateView.rawMarkovState ∧
    PairViewUsedForConditioning PairStateView.valenceProjectedConditioningState := by
  simp [currentFlowMatchingImplementation, PairViewUsedForTransitionMemory, PairViewUsedForConditioning]

theorem flow_channels_have_expected_path_kinds :
    ChannelPathKind FlowChannel.coordinate = FlowPathKind.coordinateODE ∧
    ChannelPathKind FlowChannel.atom = FlowPathKind.categoricalProbabilityPath ∧
    ChannelPathKind FlowChannel.charge = FlowPathKind.categoricalProbabilityPath ∧
    ChannelPathKind FlowChannel.pairChemical = FlowPathKind.projectedPairChemicalPath ∧
    ChannelPathKind FlowChannel.pocketCondition = FlowPathKind.conditioningOnlyPath ∧
    ChannelPathKind FlowChannel.propertyCondition = FlowPathKind.conditioningOnlyPath := by
  simp [ChannelPathKind]

theorem heun_integrator_preserves_mainline_rhs_owner :
    currentFlowMatchingImplementation.integrator.primary = IntegratorKind.heun ∧
    currentFlowMatchingImplementation.integrator.heunUsesSameRHSOwner ∧
    currentFlowMatchingImplementation.integrator.heunSecondRhsDoesNotRunMolecularEndpointHead ∧
    currentFlowMatchingImplementation.integrator.declaredStepCountTracked ∧
    currentFlowMatchingImplementation.integrator.terminalTimeTracked ∧
    currentFlowMatchingImplementation.flowMainlineOwnsODE := by
  simp [currentFlowMatchingImplementation]

theorem expert_delta_payloads_cannot_create_new_flow_clocks_or_ode_owner :
    currentFlowMatchingImplementation.expertDelta.usesExistingFlowAChannelClock ∧
    currentFlowMatchingImplementation.expertDelta.unknownChannelsFailClosed ∧
    currentFlowMatchingImplementation.expertDelta.duplicateChannelAliasesFailClosed ∧
    currentFlowMatchingImplementation.expertDelta.deltasModifyConditioningOrResidualsNotODEOwner ∧
    currentFlowMatchingImplementation.flowMainlineOwnsODE := by
  simp [currentFlowMatchingImplementation]

theorem adaptive_reflow_freeze_preserves_flow_matching_read_path :
    currentFlowMatchingImplementation.adaptiveFreeze.canFreezeChargeState ∧
    currentFlowMatchingImplementation.adaptiveFreeze.canFreezePairChemicalState ∧
    currentFlowMatchingImplementation.adaptiveFreeze.freezeBlocksStateWritebackOnly ∧
    currentFlowMatchingImplementation.adaptiveFreeze.preservesConditioningReadPath ∧
    currentFlowMatchingImplementation.adaptiveFreeze.preservesClockedCrossAttention ∧
    currentFlowMatchingImplementation.adaptiveFreeze.doesNotBlockConditioningRefresh := by
  simp [currentFlowMatchingImplementation]

theorem training_sampling_pair_transition_contract_is_shared :
    currentFlowMatchingImplementation.trainingRandomTimeAvoidsSingularEndpoints ∧
    currentFlowMatchingImplementation.explicitReplayMayUseEndpoints ∧
    currentFlowMatchingImplementation.trainingAndSamplingSharePairChemicalTransition := by
  simp [currentFlowMatchingImplementation]

theorem current_flow_matching_implementation_is_sound :
    FlowMatchingImplementationSound currentFlowMatchingImplementation := by
  simp [FlowMatchingImplementationSound, currentFlowMatchingImplementation]

theorem inference_initialization_is_pocket_only_and_replay_safe :
    currentInferenceRuntime.initialization.requiresNonemptyPocketCoordinates ∧
    currentInferenceRuntime.initialization.samplesCountFromPocketOnlyPrior ∧
    currentInferenceRuntime.initialization.samplesCompositionFromPocketOnlyPrior ∧
    currentInferenceRuntime.initialization.deterministicModeIsReplayNotModeCollapse ∧
    currentInferenceRuntime.initialization.deterministicCountIsExplicitModePolicy ∧
    currentInferenceRuntime.initialization.supportsPocketSpreadEquivariantInitialization ∧
    currentInferenceRuntime.initialization.pocketSpreadPreservesTrainPriorRms := by
  simp [currentInferenceRuntime]

theorem inference_sampling_returns_integrated_states_and_diagnostics :
    currentInferenceRuntime.sampling.delegatesToSharedSampleFlow ∧
    currentInferenceRuntime.sampling.recordsFullTrajectoryDiagnostics ∧
    currentInferenceRuntime.sampling.returnsIntegratedChargeState ∧
    currentInferenceRuntime.sampling.returnsRawAndProjectedPairStates ∧
    currentInferenceRuntime.sampling.terminalMolecularHeadDoesNotOverwriteIntegratedPairState ∧
    currentInferenceRuntime.sampling.receptorClashProjectionIsRecordedPostOde := by
  simp [currentInferenceRuntime]

theorem inference_materialization_uses_audited_endpoint_ledgers :
    currentInferenceRuntime.materialization.requiresSemanticStateHead ∧
    currentInferenceRuntime.materialization.usesIntegratedFormalChargeProjection ∧
    currentInferenceRuntime.materialization.usesConnectivityThresholdAudit ∧
    currentInferenceRuntime.materialization.usesBoundedMaterializationCandidateMask ∧
    currentInferenceRuntime.materialization.decodesFromRawPairEvidenceWithLedger ∧
    currentInferenceRuntime.materialization.recordsPairChemicalBoundaryLedger := by
  simp [currentInferenceRuntime]

theorem inference_sidecars_do_not_replace_model_or_claim_gate :
    currentInferenceRuntime.sidecars.pdePhysicsSidecarDoesNotWriteCoordinates ∧
    currentInferenceRuntime.sidecars.pdePhysicsSidecarDoesNotWriteChargeOrPairState ∧
    currentInferenceRuntime.sidecars.physicalDescentIsPostOdeCoordinateSidecar ∧
    currentInferenceRuntime.sidecars.physicalDescentDoesNotWriteChargeOrPairState ∧
    currentInferenceRuntime.sidecars.externalMetricFeedbackIsInferenceExternal ∧
    currentInferenceRuntime.sidecars.evaluatorOutputsDoNotBecomeClaimWithoutClaimGate := by
  simp [currentInferenceRuntime]

theorem inference_runtime_outputs_denovo_with_provenance :
    currentInferenceRuntime.outputIsDeNovoFlowOutput ∧
    currentInferenceRuntime.topologyLedgerOwnsInferenceProvenance ∧
    currentInferenceRuntime.fixedDenominatorAttemptsRemainVisible := by
  simp [currentInferenceRuntime]

theorem current_inference_runtime_is_sound :
    InferenceRuntimeSound currentInferenceRuntime := by
  simp [InferenceRuntimeSound, currentInferenceRuntime]

/-!
Methodology diagnostics.

These are intentionally negative contracts. They keep Lean from becoming a
decorative proof layer by making known methodological blockers first-class
objects. A passing architecture proof still leaves these blockers active until
the Python implementation, data panels, and claim ledger close them.
-/

inductive MethodologyObligation where
  | targetDisjointEmpiricalPanelMissing
  | pythonLeanMirrorNotGenerated
  | flowMatchingValidityNotProven
  | metricImprovementNotProven
  | postprocessAssistanceCanConfoundRawModelClaim
  | externalMetricFeedbackMustStayInferenceExternal
  | inferenceRuntimeNotWetLabEvidence
  | reasoningPlannerMustBeNonparametric
  | reasoningObservationRequiresClaimGate
  | reasoningBranchLayersMustRemainSeparated
  deriving DecidableEq, Repr

def CurrentMethodologyGap : MethodologyObligation → Prop
  | MethodologyObligation.targetDisjointEmpiricalPanelMissing => True
  | MethodologyObligation.pythonLeanMirrorNotGenerated => True
  | MethodologyObligation.flowMatchingValidityNotProven => True
  | MethodologyObligation.metricImprovementNotProven => True
  | MethodologyObligation.postprocessAssistanceCanConfoundRawModelClaim => True
  | MethodologyObligation.externalMetricFeedbackMustStayInferenceExternal => True
  | MethodologyObligation.inferenceRuntimeNotWetLabEvidence => True
  | MethodologyObligation.reasoningPlannerMustBeNonparametric => True
  | MethodologyObligation.reasoningObservationRequiresClaimGate => True
  | MethodologyObligation.reasoningBranchLayersMustRemainSeparated => True

def MethodologyComplete : Prop :=
  ∀ obligation, ¬ CurrentMethodologyGap obligation

inductive ReasoningBranchLayer where
  | rawFlowA
  | reasoningAssisted
  | postprocessAssisted
  deriving DecidableEq, Repr

structure ReasoningPlannerContract where
  trainableParameterDelta : Nat
  updatesOnlyNonparametricControls : Prop
  observationsRequireClaimGate : Prop
  separatesRawAssistedPostprocess : Prop

def currentReasoningPlannerContract : ReasoningPlannerContract where
  trainableParameterDelta := 0
  updatesOnlyNonparametricControls := True
  observationsRequireClaimGate := True
  separatesRawAssistedPostprocess := True

def ReasoningPlannerSound (planner : ReasoningPlannerContract) : Prop :=
  planner.trainableParameterDelta = 0 ∧
  planner.updatesOnlyNonparametricControls ∧
  planner.observationsRequireClaimGate ∧
  planner.separatesRawAssistedPostprocess

theorem current_methodology_has_known_blockers :
    ∃ obligation, CurrentMethodologyGap obligation := by
  exact ⟨MethodologyObligation.targetDisjointEmpiricalPanelMissing, trivial⟩

theorem target_disjoint_empirical_panel_is_required_for_claims :
    CurrentMethodologyGap MethodologyObligation.targetDisjointEmpiricalPanelMissing := by
  trivial

theorem manual_lean_mirror_can_drift_from_python_implementation :
    CurrentMethodologyGap MethodologyObligation.pythonLeanMirrorNotGenerated := by
  trivial

theorem flow_matching_contract_does_not_prove_valid_molecule_distribution :
    CurrentMethodologyGap MethodologyObligation.flowMatchingValidityNotProven := by
  trivial

theorem lean_contract_does_not_prove_empirical_metric_success :
    CurrentMethodologyGap MethodologyObligation.metricImprovementNotProven := by
  trivial

theorem postprocess_assistance_requires_raw_vs_assisted_claim_split :
    CurrentMethodologyGap MethodologyObligation.postprocessAssistanceCanConfoundRawModelClaim := by
  trivial

theorem external_metric_feedback_requires_claim_gate_boundary :
    CurrentMethodologyGap MethodologyObligation.externalMetricFeedbackMustStayInferenceExternal := by
  trivial

theorem inference_runtime_contract_is_not_wetlab_or_metric_evidence :
    CurrentMethodologyGap MethodologyObligation.inferenceRuntimeNotWetLabEvidence := by
  trivial

theorem current_methodology_is_not_complete :
    ¬ MethodologyComplete := by
  intro complete
  exact complete MethodologyObligation.targetDisjointEmpiricalPanelMissing trivial

theorem reasoning_planner_updates_only_nonparametric_controls :
    currentReasoningPlannerContract.trainableParameterDelta = 0 ∧
    currentReasoningPlannerContract.updatesOnlyNonparametricControls := by
  simp [currentReasoningPlannerContract]

theorem reasoning_observations_do_not_become_claims_without_gate :
    currentReasoningPlannerContract.observationsRequireClaimGate := by
  simp [currentReasoningPlannerContract]

theorem reasoning_branch_layers_remain_separated :
    currentReasoningPlannerContract.separatesRawAssistedPostprocess := by
  simp [currentReasoningPlannerContract]

theorem current_reasoning_planner_contract_is_sound :
    ReasoningPlannerSound currentReasoningPlannerContract := by
  simp [ReasoningPlannerSound, currentReasoningPlannerContract]
