# Periodic selected physical tail: exact NSR-S transport

`N2PeriodicSelectedPhysicalTailNSRSTransport20260927.lean` closes the
restricted measure interface for the original periodic canonical selected
allocation. The physical pair tail is exactly the `pairToPlane` preimage
of the Euclidean allocated tail, with the same initial index `N`.
Volume preservation and the pointwise periodic kernel identity give, for
every measurable Euclidean region, equality of its weighted-volume likelihood
integral and its pair-coordinate physical density integral. Gaussian-prior
compatibility then gives the exact selected-tail identity

```text
∫ allocatedTail N likelihood d(standard Gaussian prior)
  = standardGaussianNormalizingConstant 2
      * ∫ periodicSelectedPhysicalTail N periodicPosteriorDensity dvolume.
```

The positive normalizer transfers the previously proved finite-head
`epsilon`-normalized physical tail bound to the literal Euclidean NSR-S
Gaussian-prior likelihood: for every positive error there is one finite
selected head whose entire later tail is eventually below that error after
division by `epsilon`. This theorem retains explicit canonical `hnonescape`
and zero-fibre nonemptiness. It does not supply a generic nonlinear owner-
`G_q` physical budget, fixed-cell limit, or posterior law. Those are separate
open interfaces.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedPhysicalTailNSRSTransport20260927.lean
```

All thirteen printed theorem declarations depend only on `propext`, `Classical.choice`,
and `Quot.sound`.

## Normalized selected-tail mass: blueprint and closure

The follow-up identifies the *full* Euclidean Gaussian-prior
likelihood integral with the same normalizer times `periodicEvidence`, using
the already proved restricted transport at `Set.univ`. With the selected-tail
identity above, the normalizer cancels in the ratio. The existing P1 positive
linear evidence floor converts the selected `o_head(epsilon)` bound into
an eventually small **full-evidence-normalized** literal likelihood tail ratio.
Inputs are the prior compatibility, pair-to-plane volume preservation, and
P1 evidence floor; the output still retains `hnonescape` and zero-fibre
nonemptiness. Both declarations now pass focused Lean. If the same-prior
full-evidence equality had failed, using P1's pair-coordinate denominator
would have been invalid. The ratio theorem does not itself define the
literal Euclidean `withDensity` posterior measure or its BL limit.
The module additionally transports the P1 rescaled evidence limit to the
literal Euclidean prior, proving its leading coefficient rather than merely
inferring it in prose.

## Literal posterior-region caller blueprint

The ratio above should be unfolded against the repository's existing
`energyGapPosteriorRegionWeight` definition, with the actual periodic
`residualEnergy` and standard Euclidean Gaussian prior. This is a definitional
identity, so it must not introduce a new posterior normalizer. The output is
the same eventual tail bound stated for that literal region-weight API. The
caller now passes focused Lean; it still does not prove a normalized
`withDensity` measure or a BL limit.

## Reuse audit: periodic full-posterior BL

`P2NSRSPeriodicGenericPosteriorBridge.lean` already identifies the literal
`residualPosteriorMeasure` observable with the calibrated periodic posterior
and proves its bounded-Lipschitz limit without canonical nonescape. A
duplicate candidate was checked, then retired before registration. The
remaining selected-allocation interface is different: connect the proved
`energyGapPosteriorRegionWeight` tail ratio to the mass of the same region
under the literal `residualPosteriorMeasure`. The canonical selected fixed-cell
limit remains separate from the already proved full-posterior BL limit.

That selected-tail mass interface is now closed. The generic measurable-set
identity `residualPosteriorMeasure_toReal_apply` identifies the literal
`withDensity` posterior mass with the same full-evidence likelihood ratio.
Applying it to the original measurable `allocatedTail N` yields, under
`hnonescape`, a finite selected head whose later **literal posterior measure
mass** is eventually below any positive error. The `toReal` is legitimate
because the periodic standard Gaussian prior and positive-noise posterior
are probability measures. No selected fixed-cell limit is inferred.

## Finite selected-head capture blueprint

The original allocation is the disjoint union of its first `N` selected
cells and the later `allocatedTail N`. Its complement has vanishing literal
posterior mass by the existing F-side nonescape/evidence-floor theorem.
The new selected-tail posterior-mass estimate should therefore give, for
every positive error, one finite initial head with posterior mass eventually
above `1-error`. The proof must use the same literal allocation and posterior
measure; it requires `hnonescape`, but no fixed-cell limits. A finite-head
capture does not identify individual cell coefficients or exchange the
cellwise limit with the countable sum.

This finite-head capture is now proved. `periodicSelectedPhysicalHead` is
the literal union of cells indexed by `Finset.range N`; the complement of
that head lies in the same `allocatedTail N` or outside the full canonical
allocated region. The two posterior masses are eventually below `error/2`
by the new tail theorem and the pre-existing derived complement theorem.
Probability additivity then gives head mass `> 1-error`. The selected
head's measurability and the set inclusion are separately printed Lean
theorems. The remaining fixed-cell issue is the null-frontier/live-density
limit for each actual periodic selected cell, then coefficient assembly.

## Uniform finite-head BL blueprint

`P2N3LiteralPosteriorHeadTail` already bounds the distance between the full
posterior expectation of a unit bounded-Lipschitz test and the sum of that
test's integrals over a finite selected head by the actual posterior mass
outside the same head. Combine this exact identity with the periodic
finite-head capture above. The resulting `N` and eventual noise range must
work for **all** unit bounded-Lipschitz tests simultaneously, since the
measure-mass bound is test-independent. This gives uniform finite-head
observable approximation, not a cellwise coefficient or a limit exchange.

The theorem `exists_eventual_periodic_selectedHead_uniformBL_error_lt` now
passes focused Lean with exactly that quantifier order: the finite `N` and
eventual noise range precede `∀ test`. It reuses the existing exact literal
posterior head/complement integral identity; no new physical-cell measure or
conditional normalizer is introduced. The next edge remains fixed-cell
normal-ray indicator and live-density convergence on this allocation.
