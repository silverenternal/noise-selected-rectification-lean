# R7 manuscript `A_n` / cutoff alignment — blueprint

**Stage:** 02 coordinate/reference alignment.  
**Disposition:** audit required before any further Lean wrapper.

## Exact question

Does the active R7 manuscript define a natural-indexed scale `A_n` that can
be identified with Lean's `criticalManuscriptEscapeScale (T n)`, and does it
specify the root sequence `T n` used by the registered critical-root modules?

## Source and typed boundary

The active source is `manuscript/r2_beta_phase/log_tail_main.tex`, which
inputs `log_tail_fixed_codimension_polynomial_phase_extension.tex`. Its
critical theorem uses a continuous noise parameter `L = log (1 / epsilon)`,
a positive root `T_L`, and

\[
  A_L = \log(1+T_L).
\]

The existing Lean boundary is instead a supplied natural-indexed function
`T : Nat -> Real`, with

```lean
forall n, scalarLogTailPhase 1 (n : Real) (1 / 2) (T n) = 0
```

and the scale `criticalManuscriptEscapeScale (T n)`.

## Earliest admissible result

First audit whether the source supplies the missing index map `n |-> L_n`,
the selected roots `T_{L_n}`, and a declaration equating its scale with the
Lean sequence. If it does, state exactly that equality and prove it. If it
does not, record the missing data and do not create a tautological `A_n`
definition in Lean: that would merely rename `log (1 + T n)` and would not
connect any manuscript object.

## Falsification test

Search every active R7 TeX input for a literal natural-indexed `A_n` and
inspect each critical-scale definition. The route is blocked if the source
contains only `A_L` (or another non-natural parameter) and no selected
sequence or index map.

## Scope boundary

This audit cannot establish a full posterior law, a uniform target, an `L1`
limit, conventional total variation, or Scheffe.
