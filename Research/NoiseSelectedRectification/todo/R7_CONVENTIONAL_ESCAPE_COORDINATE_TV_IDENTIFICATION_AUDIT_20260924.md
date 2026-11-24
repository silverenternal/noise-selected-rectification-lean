# R7 conventional escape-coordinate TV identification audit — 2026-09-24

## Question

Can the conventional manuscript statement

\[
 (\operatorname{sgn}X,\;\log(1+X^2)/A_L)\ \longrightarrow_{\rm TV}\
 \operatorname{Unif}\{-1,+1\}\otimes\operatorname{Unif}(0,1)
\]

be identified with the Lean functional `physicalDensityTV`?  **No, not from
currently registered results.**  A strictly narrower, fully checked tagged
coordinate interface is now registered in
`R7TaggedCoordinateDensityInterface20260924.lean`.

## What is closed

Let

```text
F_{L,beta}(x,y) = ((x^2, sign x), a_{beta}(x)y / exp(-L))
```

be `r7PhysicalToTaggedMap L beta`.  For every positive selected-head raw
mass, `physical_posterior_and_candidate_tagged_common_reference` proves

```text
map F physicalPosterior = r7TaggedTargetReference.withDensity D
map F selectedHeadCandidate = r7TaggedTargetReference.withDensity Q.
```

Here `r7TaggedTargetReference` is itself the pushforward of product Lebesgue
by the square/sign/normal map.  It is the correct reference for a real-valued
sign tag; ambient Lebesgue on the tag coordinate would be wrong.  The same
module proves

```text
physicalDensityTV taggedReference D.toReal Q.toReal
 = physicalDensityTV physicalReference posteriorDensity candidateDensity.
```

The equality is via the independently proved common omitted posterior mass.
It is an equality of the project-defined half-real-density `L¹` expressions,
not an assertion about signed-measure variation or a supremum over events.
Focused replay passed on 2026-09-24 with only Lean's standard logical axioms.

## What has additionally closed for the named escape reference

The previous version of this audit predated the registered R7 escape
middleware.  The following statements are now kernel-checked for every
literal `A > 0`:

1. `R7AEInverseFactor20260924` gives exact D and Q normal-marginal
   `escapeInverseDensity` representations over
   `escapePositiveReference.withDensity escapeSquareLogDensity`.
2. `R7PhysicalSelectedCandidateEscapeDensity20260924` composes Q with the
   physical selected candidate under its explicit positive selected-head mass
   premise.
3. `R7NormalMarginalL1Contraction20260924`,
   `R7NormalMarginalToReal20260924`, and
   `R7EscapeL1BaseTransport20260924` prove the named-reference real-density
   `L¹` contraction and, along the existing positive critical-root successors,
   its convergence to zero.

Thus Fubini, the square/sign-to-positive-escape CoV, and the D-versus-Q
marginal density comparison are no longer open within this **named restricted
positive escape reference**.  The reference is precisely the restriction of
`count × volume` to `Bool × (0,∞)`, subsequently weighted by the explicit
square/log Jacobian.  It is not yet the manuscript's uniform target law.

## Why this still does not identify the manuscript TV theorem

The manuscript coordinate compares the full posterior escape law with
`Unif{-1,+1} ⊗ Unif(0,1)`.  The completed R7 result instead compares the full
posterior with its selected-head candidate on a positive half-line reference
whose density includes
`A exp(Ay)/(2 sqrt(exp(Ay)-1))`.  To promote it, the remaining independent
requirements are:

1. choose a positive manuscript root sequence and prove its selection/index
   properties. The critical root equation and the denominator `log(1+T)` are
   now algebraically aligned by `R7CriticalManuscriptCutoffAlignment20260924`;
   positivity and a named sequence remain separate;
2. prove the full-posterior escape density itself converges to the stated
   discrete-sign uniform target on the manuscript window, with correct
   support, normalization, and endpoint convention;
3. define the intended setwise-TV or explicitly stated density-TV functional
   and prove the required identification/Scheffé theorem.

The D–Q convergence proved here only says truncating to the selected head is
asymptotically harmless in the named escape density functional.  It cannot
supply the missing full-posterior-to-uniform asymptotic analysis.

## Non-derivability check

Even a common-reference density identity before projection cannot by itself
preserve a TV distance after a coordinate map.  On a two-point source, the
probabilities `δ₀` and `δ₁` have TV distance one, whereas the constant map to
one point sends both to the same law, with TV distance zero.  Thus no theorem
can infer the conventional marginal TV equality merely by applying the
non-injective `E_A` to the established physical/tagged equality.  The missing
marginal density calculation is mathematically substantive, rather than an
API renaming task.

## Minimal executable blueprint

1. Define the finite discrete-sign escape reference and `E_A`; prove
   measurability for `A>0`.
2. State the exact pushed-forward `withDensity` formula for the normalized
   physical posterior under `E_A ∘ r7PhysicalToTaggedMap`; prove it through
   the required Fubini and square/sign branch COV.
3. Define the uniform target density and prove both sides have mass one.
4. Prove the manuscript pointwise density limit and invoke a checked
   `L¹`/Scheffe lemma.  Only then may its half-density-`L¹` be called the
   conventional coordinate TV after an explicit definition of that TV.

Until steps 1--4 are completed, the correct claim is the narrower physical /
tagged common-reference `L¹` equality above.
