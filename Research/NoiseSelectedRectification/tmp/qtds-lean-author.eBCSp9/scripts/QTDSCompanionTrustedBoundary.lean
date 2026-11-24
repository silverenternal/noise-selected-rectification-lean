import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
import Research.NoiseSelectedRectification.P2StrictProfileTubeGeometry
import Research.NoiseSelectedRectification.P2ProfileRootCountability
import Research.NoiseSelectedRectification.P2ProfileLiteralComplementGap
import Research.NoiseSelectedRectification.P2ProfileSheetDerivative
import Research.NoiseSelectedRectification.P2ProfileGaussianDensity
import Research.NoiseSelectedRectification.P2ProfileIsolatedTubeMass
import Research.NoiseSelectedRectification.P2ProfileSheetEvidence
import Research.NoiseSelectedRectification.P2ProfileFullEvidence
import Research.NoiseSelectedRectification.P2ProfilePosteriorMeasure
import Research.NoiseSelectedRectification.P2ProfileRootPosteriorRemainder
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#assert_qtds_companion_boundary" : command => do
  let env ← getEnv
  let allowed : NameSet :=
    ({} : NameSet) |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if (`VPSP).isPrefixOf name then
      checked := checked + 1
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms.toList do
        unless allowed.contains axiomName do
          throwError "untrusted axiom {axiomName} is reachable from {name}"
  if checked == 0 then
    throwError "trusted-boundary audit selected no VPSP declarations"
  logInfo m!"QTDS Lean companion trusted boundary checked {checked} VPSP declarations"

#assert_qtds_companion_boundary
