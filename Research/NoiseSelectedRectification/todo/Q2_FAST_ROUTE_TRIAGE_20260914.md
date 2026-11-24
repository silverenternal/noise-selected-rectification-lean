# Q2 fast-route theorem triage (2026-09-14)

Status: **decision aid only.** This file governs the fastest defensible route
to a Q2 submission with substantial, demonstrable originality and a
firstness-supported claim by 2026-09-21. It does not itself establish
priority, originality, journal fit, or submission readiness. It ranks
candidates by the sprint gates in `06_one_week_q2_paper_sprint_20260914.md`:
complete proof, adversarial scope check, and theorem/page-level primary-source
comparison. New formulae, Lean algebra atoms, or inaccessible sources are not
evidence of firstness.

Task allocation is controlled by the later
`13_q2_one_week_high_originality_submission_directive_20260914.md`. This
triage supplies candidate-specific evidence only; it cannot relax that
directive's proof, primary-source, independent-audit, reproducibility, or
journal-fit requirements.

## Decision rule

A route is useful this week only when it has: (i) a statement beyond a fixed compact Laplace calculation; (ii) a finite proof DAG whose open nodes are named; (iii) recoverable closest primary comparators; and (iv) a concrete adverse result that retires or narrows it. No route now satisfies all release gates.

## Ranked route decision

| Rank | Route | Proof state | Decision |
| --- | --- | --- | --- |
| 1 | R7 exact logarithmic-tail escape classification | Complete conventional analysis proof and independent adversarial audit for the exact family; priority unverified | It is the working proof lead pending the theorem-level primary-source gate. It has a regular noncompact zero fibre whose normal scale vanishes only at infinity, with a changed escape coordinate and a `log log` boundary. It is not an originality or submission claim until the source table passes. |
| 2 | R4 coalescing permanently degenerate contacts | T1, T2, M1, T3 conventionally proved; scale algebra Lean-checked | Keep as proof-complete fallback manuscript. It is fastest to a reviewable draft, but uniform/degenerate asymptotic precedents make originality unresolved. Its remaining high-value work is source comparison. |
| 3 | R7 finite-tail robustness and asymmetric escape | Evidence limits and critical/supercritical TV atoms are independently audited under finite two-sided tail limits | Continue only as an extension of rank 1. Asymmetric weights are useful but less distinctive than the logarithmic-tail classification, and this extension does not clear the source/priority gate. |
| 4 | R7 literal beta model | Complete exact scalar result | Use as proposition/example or fallback short note after source comparison. It is too narrow to be the preferred main theorem. |
| 5 | R5 nonproper Gaussian boundary; R1 weak-prior sharpness | Scoped examples passed | Retain as limitations/counterexamples. Neither has a theorem-level priority audit or a main-paper package. |
| 6 | R2 local rank-power and G1--G4 | Local result passed; global parents open/blocked | Defer: no finite path reaches a stronger global theorem this week. |

R7 is now the working proof lead because its independent audit passes in
`R2_BETA_LOG_TAIL_ADVERSARIAL_AUDIT_20260914.md`; retain R4 as the
proof-complete fallback. The remaining decision gate is a theorem-level
source comparison. If that gate fails, retain the exact-family theorem as a
proved scoped result but do not present it as the desired high-originality
paper.

## Candidate A: logarithmic-tail escape classification

### Exact theorem candidate

Let `X,Y` be independent standard normals, `alpha in R`, and

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Z_alpha(epsilon) = E exp(-F_alpha(X,Y)^2/(2 epsilon^2)),
L = log(1/epsilon).
```

For `alpha <= 1/2`, let `T_L` solve

```text
T_L - 2 alpha log(1+T_L) = 2L.
```

The exact-family candidate is, as `epsilon -> 0+`,

```text
alpha > 1/2:
  Z_alpha/epsilon -> B(1/2,alpha-1/2)/sqrt(2*pi),
  tilted Law(X) -> TV (1+x^2)^(-alpha) dx/B(1/2,alpha-1/2).

alpha = 1/2:
  Z_alpha/[epsilon log(1+T_L)] -> 1/sqrt(2*pi),
  (sgn X, log(1+X^2)/log(1+T_L))
    -> TV Unif({-1,+1}) tensor Unif(0,1).

alpha < 1/2, kappa=1/2-alpha:
  Z_alpha/[epsilon T_L^kappa] -> 1/(kappa sqrt(2*pi)),
  X/sqrt(T_L) -> TV kappa |y|^(-2 alpha) 1_{|y|<1} dy.
```

It is not a general noncompact coarea, minimum-at-infinity, NSR-S, or priority theorem.

### Finite proof DAG

```text
exact Y integration
  -> exact T=X^2 density and K_L normalizer
  -> cutoff uniqueness and T_L asymptotics
  -> alpha > 1/2: dominated convergence + Scheffe
  -> alpha < 1/2: regular-variation bulk
       -> quantitative relative-strip mass -> outer-tail bound
       -> K_L limit -> explicit pushforward density -> Scheffe [proved]
  -> alpha = 1/2: logarithmic-coordinate Jacobian
       -> fixed-width-in-t transition control -> inner/outer mass bounds
       -> K_L limit -> explicit pushforward density -> Scheffe [proved]
  -> independent proof audit -> theorem/page comparison table.
```

The two transition/pushforward branches were material gates and are now closed
for the exact family by `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`. Its
relative-strip estimate, fixed-width-in-`t` critical transition control,
explicit pushforward densities, and Scheffe steps remove Review-2. The
independent audit passes after the fixed-window constant was corrected to
`O(M/T)`; none of this proves stability beyond the exact family.

### Required primary comparators

| Source | Verified access state | Required theorem-level comparison |
| --- | --- | --- |
| Maslov--Fedoryuk, *Logarithmic asymptotic of the Laplace integrals*, Math. Notes 30 (1981), 880--883, DOI `10.1007/BF01140224` | Primary Math-Net scan and Theorems 1--3 recovered; fixed compact support and unnormalized log asymptotics | The checked theorems do not allow R7's escaping mass or prove its `log log`/TV conclusions; see `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`. |
| Chebotarev, *Formula for the second term of the logarithmic asymptotic of Laplace integrals*, Math. Notes 34 (1983), 620--625, DOI `10.1007/BF01141780` | Primary Math-Net scan and Theorems 1--2 recovered; compact support and unnormalized log asymptotics | The checked theorems do not subsume the R7 soft cutoff, trichotomy, or TV law; see `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`. |
| Schillings--Sprungk--Wacker, *On the convergence of the Laplace approximation*, Numer. Math. 145 (2020), 915--971, DOI `10.1007/s00211-020-01131-1` | Primary Assumptions 1--2 and Theorem 2, pp. 920--925, read | Its unique minimizer and positive-definite Hessian assumptions fail for R7's noncompact zero fibre and degenerating normal Hessian. This is a checked normalized-law non-inclusion, not a priority conclusion; see `R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md`. |
| Watanabe, *Algebraic Analysis for Nonidentifiable Learning Machines*, Neural Comput. 13 (2001), 899--933, DOI `10.1162/089976601300014402` | The May 2000 author manuscript and recovered journal Theorems 1--2 (printed pp. 903--904) give iid expected-free-energy `log log` asymptotics, with Theorem 2 using a compact smooth prior; see `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`. | The checked published theorems do not state R7's noncompact Gaussian evidence, exact constant, or escaping TV law. This is theorem-scope non-inclusion only, not a priority conclusion. |
| Temme, *Uniform asymptotic expansions of Laplace integrals*, Analysis 3 (1983), 221--249, DOI `10.1524/anly.1983.3.14.221` | CWI report TW 224/82, Theorem 3.3, p. 11 recovered | The checked finite-endpoint/simple-saddle theorem does not directly instantiate A; record only that limited non-inclusion. |

For each source recover theorem/page, displayed integral, domain/compactness hypotheses, mechanism, and normalized-law topology. Missing text remains an open gate, never priority evidence.

### Falsification condition

Retire Candidate A as a high-originality lead if: a recovered primary theorem specializes to this family with the same or stronger trichotomy; independent audit finds an error in the completed proof; the result is narrowed to only the `alpha=0` literal case; or a counterexample contradicts an asserted constant or TV law.

## Candidate B: coalescing-contact fallback

For `m,n >= 1`, bounded continuous `rho` with `rho(0)>0`, `r_tau(x)=x^m(x-tau)^n`, and `delta_epsilon=epsilon^(1/(m+n))`, the R4 package gives compact-uniform evidence and normalized-TV convergence at `tau=delta_epsilon lambda`, the matching

```text
H_mn(lambda)=C_m lambda^(-n/m)+C_n lambda^(-m/n)
  + o(lambda^(-n/m)+lambda^(-m/n)),
```

and the separated-coalescing original-variable two-root expansion. Its finite proof DAG is closed in `R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` and `R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`.

Its remaining required comparators are Temme 1983/1985 (uniform real-Laplace normal forms), Bleistein 1968 (nearby stationary points), Bennett--Howls--Nemes--Olde Daalhuis 2018 (adjacent degenerate saddles/remainders), and Schillings--Sprungk--Wacker 2020 plus recovered Helin--Kretschmann pages (normalized laws). A parameter-uniform degenerate real-Laplace theorem that instantiates the polynomial family with separated matching retires R4 as a novelty lead. Fixed-phase, simple-saddle, or unique-nondegenerate theorems do not decide that question without feature comparison.

## 24-hour binary gate

1. Completed: independently audit Candidate A's completed transition estimates, normalizers, and every use of Scheffe; see `R2_BETA_LOG_TAIL_ADVERSARIAL_AUDIT_20260914.md`.
2. Recover the theorem pages required for the logarithmic/minimum-at-infinity comparison table and decide inclusion feature by feature; one recovered source is progress, not a cleared priority gate.
3. A is the working proof lead while step 2 is open, with B as backup. If step 2 finds subsumption or cannot support the required claim, record A as narrowed or retired as a high-originality lead.

## Evidence used

`06_one_week_q2_paper_sprint_20260914.md`, `POST_R4_PRIORITY_GATE_AUDIT_20260914.md`, `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`, `R2_NONCOMPACT_BETA_PHASE_SCALED_LAW_EVIDENCE_20260914.md`, `R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md`, `R2_FINITE_TAIL_CRITICAL_TV_REPAIR_20260914.md`, `R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`, `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`, `R2_BETA_PHASE_INDEPENDENT_PROOF_REVIEW_20260914.md`, `R2_BETA_PHASE_EXPANDED_PRIMARY_AUDIT_20260914.md`, `R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md`, `R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`, and `R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`.
