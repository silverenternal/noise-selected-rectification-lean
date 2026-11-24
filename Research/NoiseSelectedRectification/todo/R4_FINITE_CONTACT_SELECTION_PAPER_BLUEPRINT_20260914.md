# R4 finite-contact Gaussian selection: paper theorem blueprint

Status: `retired` as the high-originality lead theorem for the one-week paper
sprint. The theorem has a complete conventional proof, but the primary-source
audit identifies it as a routine finite composition of classical local
degenerate Laplace laws.

## Proposed theorem

Let `I` be a compact real interval, let `rho : I -> R` be continuous and
strictly positive, and let `r : I -> R` have finitely many zeroes
`Z = {z_1, ..., z_N}`. Suppose that for each `z_i` there are an integer
`k_i >= 1` and a nonzero `a_i` such that

```text
r(z_i + h) = a_i h^(k_i) + o(|h|^(k_i))
```

within `I`, and that the complement of disjoint fixed contact neighborhoods
has `|r| >= eta > 0`. Define

```text
E_epsilon(A) = integral_A rho(x) exp(-r(x)^2 / (2 epsilon^2)) dx.
```

Then, with `K = max_i k_i`, the normalized measures with density proportional
to `rho(x) exp(-r(x)^2/(2 epsilon^2))` converge to the discrete law supported
on `{z_i : k_i = K}`, with weights proportional to

```text
rho(z_i) |a_i|^(-1/K).
```

Equivalently, every contact with `k_i < K` has normalized mass tending to
zero, and the unnormalized total evidence is asymptotic to

```text
epsilon^(1/K) * integral_R exp(-|u|^(2K)/2) du
  * sum_{k_i = K} rho(z_i) |a_i|^(-1/K).
```

The endpoint requires careful one-sided modifications for contacts at an
endpoint of `I`; the first draft may assume all contacts are interior.

## Existing verified seed

`P2TwoContactGaussianSelection.lean` proves the special case with standard
Gaussian density, `r(x) = x^2 (x - 1)^4`, two fixed cutoffs, and the conclusion
that the quartic contact cutoff has evidence ratio tending to one. This is an
example of the proposed theorem with orders two and four, not the proposed
theorem itself.

## Atomic proof DAG

1. Choose pairwise-disjoint contact neighborhoods and prove the exterior
   energy gap.
2. From the order expansion, choose a local rescaled dominance envelope and
   prove the local change-of-variable formula.
3. Prove for each contact the exact local asymptotic
   `E_epsilon(U_i) / epsilon^(1/k_i) -> rho(z_i)|a_i|^(-1/k_i) C_{k_i}`.
4. Compare every lower order to `epsilon^(1/K)` and show its normalized
   contribution vanishes.
5. Sum the finitely many maximal-order limits and bound the exterior term by
   an exponentially small multiple of the prior mass.
6. Derive convergence against bounded continuous tests, hence weak convergence
   to the stated finite atomic law.

## Priority decision

`R4_FINITE_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md` retires this route as
a high-novelty result. The local order law is standard generalized
Laplace/Watson asymptotics, and the proposed maximum-order selection follows
by a finite sum and an elementary exterior estimate. This decision does not
invalidate the theorem, its proof, or the Lean-checked explicit calibration.

## Formalization boundary

The existing explicit model theorem and reusable ratio algebra remain Lean
evidence. The general asymptotic may initially be conventionally proved in
the manuscript, but each elementary comparison that is reused in the project
must have a matching Lean atom or a clearly labelled nonformal appendix proof.
No statement here implies a general NSR-S theorem.
