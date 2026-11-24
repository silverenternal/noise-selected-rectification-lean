import Research.NoiseSelectedRectification.P1UniformlySeparatedCleanFibreClass
import Lean.Util.CollectAxioms

open Lean Elab Command

elab "#assert_qtds_core_trusted_boundary" : command => do
  let env ← getEnv
  let target : Name := `VPSP.P1UniformlySeparatedCleanFibreClass
  let allowed : NameSet :=
    ({} : NameSet) |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if target.isPrefixOf name then
      checked := checked + 1
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms.toList do
        unless allowed.contains axiomName do
          throwError "untrusted axiom {axiomName} is reachable from {name}"
  if checked == 0 then
    throwError "trusted-boundary audit selected no QTDS core declarations"
  logInfo m!"QTDS core trusted boundary checked {checked} declarations"

#assert_qtds_core_trusted_boundary
