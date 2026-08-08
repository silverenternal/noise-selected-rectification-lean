/-!
Training-data significance contract for FlowA.

This module proves a bounded statement: a concrete dataset certificate can
support unknown-pocket fitting evidence only when scale, target/homology/
scaffold disjointness, positive/negative metric supervision, data quality,
mechanism coverage, loss coverage, and expert-loop readiness are all present.

It does not prove empirical endpoint success after training.
-/

namespace FlowA

structure FamilyCoverage where
  rowCount : Nat
  uniqueTargets : Nat
  uniqueScaffolds : Nat
  deriving DecidableEq, Repr

structure TrainingDataCertificate where
  trainRows : Nat
  devRows : Nat
  combinedRows : Nat
  trainUniqueTargets : Nat
  devUniqueTargets : Nat
  trainUniqueScaffolds : Nat
  devUniqueScaffolds : Nat
  targetOverlapCount : Nat
  homologyOverlapCount : Nat
  scaffoldOverlapCount : Nat
  smilesOverlapCount : Nat
  lowQED : FamilyCoverage
  weakGNINA : FamilyCoverage
  poseBusters : FamilyCoverage
  druglikePositiveRows : Nat
  bindingPositiveRows : Nat
  poseGeometryPositiveRows : Nat
  sampleCoordinateFailureCount : Nat
  rdkitProblemCount : Nat
  aromaticSampleCount : Nat
  chargedSampleCount : Nat
  splitContractReady : Bool
  datasetSummaryReady : Bool
  foundationReady : Bool
  dataMechanismCoverageReady : Bool
  mainlineConsumptionReady : Bool
  dataQualityReady : Bool
  batchLossCoverageReady : Bool
  expertLoopReady : Bool
  requiredMechanismsReady : Bool
  requiredLossesReady : Bool
  deriving DecidableEq, Repr

def FamilyCoverage.Significant
    (family : FamilyCoverage)
    (minRows minTargets minScaffolds : Nat) : Prop :=
  family.rowCount ≥ minRows ∧
  family.uniqueTargets ≥ minTargets ∧
  family.uniqueScaffolds ≥ minScaffolds

def NonToyDataEvidence (certificate : TrainingDataCertificate) : Prop :=
  certificate.trainRows ≥ 2000 ∧
  certificate.devRows ≥ 200 ∧
  certificate.combinedRows = certificate.trainRows + certificate.devRows ∧
  certificate.trainUniqueTargets ≥ 2000 ∧
  certificate.devUniqueTargets ≥ 200 ∧
  certificate.trainUniqueScaffolds ≥ 1000 ∧
  certificate.devUniqueScaffolds ≥ 150

def HasUnknownPocketSplitEvidence (certificate : TrainingDataCertificate) : Prop :=
  certificate.devRows > 0 ∧
  certificate.splitContractReady = true ∧
  certificate.targetOverlapCount = 0 ∧
  certificate.homologyOverlapCount = 0 ∧
  certificate.scaffoldOverlapCount = 0 ∧
  certificate.smilesOverlapCount = 0

def HasMetricOutcomeSupervision (certificate : TrainingDataCertificate) : Prop :=
  certificate.lowQED.Significant 1000 1000 500 ∧
  certificate.weakGNINA.Significant 100 100 50 ∧
  certificate.poseBusters.Significant 200 200 100 ∧
  certificate.druglikePositiveRows ≥ 1000 ∧
  certificate.bindingPositiveRows ≥ 2000 ∧
  certificate.poseGeometryPositiveRows ≥ 2500

def HasChemistryDiversitySignal (certificate : TrainingDataCertificate) : Prop :=
  certificate.aromaticSampleCount > 0 ∧
  certificate.chargedSampleCount > 0

def HasCleanStructuralEvidence (certificate : TrainingDataCertificate) : Prop :=
  certificate.sampleCoordinateFailureCount = 0 ∧
  certificate.rdkitProblemCount = 0

def HasMechanismLearningRoute (certificate : TrainingDataCertificate) : Prop :=
  certificate.datasetSummaryReady = true ∧
  certificate.foundationReady = true ∧
  certificate.dataMechanismCoverageReady = true ∧
  certificate.mainlineConsumptionReady = true ∧
  certificate.dataQualityReady = true ∧
  certificate.batchLossCoverageReady = true ∧
  certificate.expertLoopReady = true ∧
  certificate.requiredMechanismsReady = true ∧
  certificate.requiredLossesReady = true

def SupportsUnknownPocketFitting (certificate : TrainingDataCertificate) : Prop :=
  NonToyDataEvidence certificate ∧
  HasUnknownPocketSplitEvidence certificate ∧
  HasMetricOutcomeSupervision certificate ∧
  HasChemistryDiversitySignal certificate ∧
  HasCleanStructuralEvidence certificate ∧
  HasMechanismLearningRoute certificate

def ClaimsEmpiricalEndpointSuccess (_certificate : TrainingDataCertificate) : Prop :=
  False

theorem unknown_pocket_fitting_support_requires_disjoint_evidence
    {certificate : TrainingDataCertificate}
    (support : SupportsUnknownPocketFitting certificate) :
    HasUnknownPocketSplitEvidence certificate :=
  support.right.left

theorem unknown_pocket_fitting_support_requires_metric_supervision
    {certificate : TrainingDataCertificate}
    (support : SupportsUnknownPocketFitting certificate) :
    HasMetricOutcomeSupervision certificate :=
  support.right.right.left

theorem unknown_pocket_fitting_support_requires_mainline_learning_route
    {certificate : TrainingDataCertificate}
    (support : SupportsUnknownPocketFitting certificate) :
    HasMechanismLearningRoute certificate :=
  support.right.right.right.right.right

theorem lean_data_certificate_does_not_claim_endpoint_success
    (certificate : TrainingDataCertificate) :
    ¬ ClaimsEmpiricalEndpointSuccess certificate := by
  intro empiricalClaim
  exact empiricalClaim

end FlowA
