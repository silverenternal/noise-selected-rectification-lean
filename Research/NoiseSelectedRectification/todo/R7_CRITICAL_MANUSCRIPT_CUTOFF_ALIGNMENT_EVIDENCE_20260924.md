# R7 critical manuscript cutoff alignment — evidence

`R7CriticalManuscriptCutoffAlignment20260924.lean` proves
`scalarLogTailPhase_critical_root_iff_manuscriptCutoff` by expanding the
phase and real-ring algebra.  Thus each already selected critical Lean root
has exactly the cutoff equation printed in `log_tail_section.tex`, and its
named scale is literally `log(1+T)`.  The same registered module now proves
`criticalManuscriptEscapeScale_pos_of_nat_pos` and
`criticalManuscriptEscapeScale_pos_succ`: a supplied nonnegative critical-root
sequence has strictly positive manuscript escape scale at each positive natural
cutoff (hence at every successor).  This discharges precisely the positive-scale
side condition needed by the physical selected-candidate escape-density
interface.  `#print axioms` reports only standard Lean foundations.

The atom does not prove root existence or selection.  Its scale positivity is
conditional on a supplied root sequence and does not prove the full
posterior-to-uniform limit, setwise TV, or Scheffé.

Registration replay passed: 14,471 VPSP declarations; shell and diff checks
passed; coverage 537 / 1,148 / 0 / 0. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_cutoff_scale_positivity.json`, SHA-256
`cf17cb64daedce7727387b91bdeb0100455f130c6b05f998b58c0e810edbbb8c`.
