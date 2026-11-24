# R7 full-posterior to uniform target — exact analytic blocker

**Status:** blocked at the scalar asymptotic producer; reference and TV APIs
are no longer blockers.

For canonical critical roots `T_n`, put

```text
A_n = log (1 + T_n),
q_n(r) = A_n * h(A_n r) * Dsoft(g(A_n r)-g(A_n)) / K_n.
```

The new middleware proves that the actual sign/escape posterior density is
`q_n(r)/2` on each sign and that conventional event-supremum TV to
`Unif(Bool) ⊗ Unif(0,1)` is exactly its half-`L¹` distance.  It also proves
both sides are probability densities.  Hence no further Fubini, Jacobian,
normalization, sign-reference, or setwise-TV theorem is missing.

The exact remaining mathematical producer is either of the equivalent facts

```text
q_n(r) → 1_(0,1)(r)  for a.e. r>0,
```

followed by a checked Scheffé lemma, or directly

```text
∫_(0,∞) |q_n(r) - 1_(0,1)(r)| dr → 0.
```

For a pointwise proof, the still-unassembled atoms are:

1. for fixed `0<r<1`,
   `Dsoft(g(A_n r)-g(A_n)) → 1`;
2. for fixed `r>1`, the same soft-cutoff factor tends to zero;
3. an a.e. exclusion of the endpoints `r=0,1` and a general or specialized
   Scheffé bridge.

The former Jacobian-correction item is now closed:
`tendsto_criticalEscapeH_mul_atTop_one` proves
`h(A_n r)→1` for every fixed `r>0` from only `A_n→∞`.
The scale/normalizer item is also closed, with exact successor indexing, by
`tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one`; its
canonical specialization is
`tendsto_selectedCriticalRoots_escapeScale_div_scalarEquation49K_one`.

Existing D–Q escape TV convergence cannot discharge any of items 1–5: it
only says the full posterior is close to its selected-head candidate.  Until
the scalar producer above is kernel-checked, the manuscript uniform-target
limit and its conventional TV convergence remain blocked rather than passed.
