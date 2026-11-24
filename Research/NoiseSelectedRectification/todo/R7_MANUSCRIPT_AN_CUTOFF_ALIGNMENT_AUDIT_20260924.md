# R7 manuscript `A_n` / cutoff alignment audit — 2026-09-24

**Disposition:** blocked at the source-to-Lean indexing boundary; no new Lean
registration is justified.

## Finding

The requested manuscript object `A_n` is absent from the active manuscript
source. The active fixed-codimension theorem instead says, at criticality,

\[
  S_L(T_L)=0, \qquad A_L=\log(1+T_L),
\]

where `L = log(1 / epsilon)` is continuous. The related scalar critical
coefficient extensions use the same `T_L,A_L` notation. They do not choose a
natural subsequence `L_n`, define `A_n`, or give a function selecting
`T_{L_n}`.

The already registered Lean modules correctly cover a narrower statement:

| Item | Exact object | Status | Evidence |
| --- | --- | --- | --- |
| Root/cutoff algebra | `scalarLogTailPhase 1 L (1/2) T = 0 iff T - log(1+T) = 2L` | passed | `R7CriticalManuscriptCutoffAlignment20260924` |
| Lean scale | `criticalManuscriptEscapeScale T = log(1+T)` | passed | same module, definitional equality |
| Natural sequence scale growth | supplied `T : Nat -> Real` rooted at `L=n` | passed, conditional | `R7CriticalManuscriptEscapeScaleGrowth20260924` |
| Manuscript-to-natural indexing | `L_n`, `T_{L_n}=T n`, and `A_n=A_{L_n}` | absent | active TeX source has no such data |

Thus the proved Lean equality identifies its named scale with the manuscript
*formula* once identical `L,T` values are supplied. It does not identify a
manuscript natural sequence, because the manuscript does not presently
declare one.

## Minimal obstruction

Let `T : Nat -> Real` be the Lean input. To make an `A_n` alignment have
content, a producer must provide all of:

1. an index map `Lseq : Nat -> Real` from the manuscript noise parameter;
2. selected manuscript roots `Tman : Real -> Real` with the manuscript
   cutoff equation at `Lseq n`;
3. `T n = Tman (Lseq n)`; and
4. a manuscript declaration `A_n = log (1 + Tman (Lseq n))`.

Only then is the desired conclusion a direct algebraic consequence of the
registered formula. Without (1)--(4), defining `A_n` in Lean as
`log (1 + T n)` adds no source bridge and fails the interface-first rule.

## Replayed evidence

The following source facts were rechecked against the current files:

| File | Location | Rechecked fact |
| --- | --- | --- |
| `manuscript/r2_beta_phase/log_tail_fixed_codimension_polynomial_phase_extension.tex` | theorem lines 34--42 | defines `T_L` by `S_L(T_L)=0` and `A_L=log(1+T_L)` |
| `manuscript/r2_beta_phase/log_tail_critical_coefficient_stability_extension.tex` | lines 6--18 | repeats continuous `T_L,A_L` scale |
| `manuscript/r2_beta_phase/log_tail_critical_asymmetric_tails_extension.tex` | lines 7--17 | imports the same `T_L,A_L` quantities |
| `R7CriticalManuscriptCutoffAlignment20260924.lean` | declarations 16--44 | exact root-equation and scale-formula bridge |
| `R7CriticalManuscriptEscapeScaleGrowth20260924.lean` | declaration 18--27 | only a supplied natural root sequence at cutoffs `n` |

Repository-wide TeX searches for `A_n` and equivalent subscript spellings
found no active manuscript definition. The only relevant active notation is
`A_L`.

## Registration decision

No Lean file, import list, or trusted-boundary registration is changed. A
new theorem would require an explicit manuscript producer for the four
missing data above; a pure alias would be a non-progress wrapper. Existing
registered alignment modules were focused-replayed successfully with

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalManuscriptCutoffAlignment20260924.lean
lake env lean Research/NoiseSelectedRectification/R7CriticalManuscriptEscapeScaleGrowth20260924.lean
lake env lean Research/NoiseSelectedRectification/R7CriticalSelectedEscapeScaleInterface20260924.lean
```

Each printed only `propext`, `Classical.choice`, and `Quot.sound` as axioms.
`git diff --check` also passed. This audit is the complete earliest output for
the current source state.

No conclusion here concerns full posterior convergence, a uniform law, total
variation, or Scheffe.
