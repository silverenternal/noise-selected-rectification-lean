# R2 local rank-power paper assessment (2026-09-14)

## Checked result

`R2MovingProductSlabFullEvidence.lean` proves

```lean
VPSP.R2MovingProductSlabFullEvidence
  .exists_fullEvidence_ge_noise_pow_of_movingProductSlab
```

For a clean NSR-S stratum point `x`, local ownership, and a compatible
Gaussian prior, it gives positive `c, epsilon0` such that, for
`0 < epsilon <= epsilon0`,

```text
c * epsilon ^ normalRank(x)
  <= integral residualGaussianLikelihood(data, epsilon) dmu.
```

The witness is specifically the literal nonlinear image of a normal
`epsilon`-ball times a fixed tangent ball supplied by
`R2MovingProductSlabLowerBound`.  The final step uses fixed-noise
integrability and pointwise nonnegativity to pass from that physical subset
to full evidence.

Checked command:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabFullEvidence.lean
```

It reports only the accepted logical boundary axioms:
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact relation to existing results

`P2NSRSLocalEvidenceLower.exists_fullEvidence_ge_noise_pow_rank` already
proves the same full-evidence lower-bound conclusion through a round local
inverse cell.  Thus the new theorem is not a stronger scalar asymptotic
claim.  Its added content is a checked, geometrically sharper witness:
normal noise scale in the normal directions and fixed positive tangent
thickness, with a live nonlinear COV factor.

The current R2 line does **not** prove any of the following:

- a matching evidence upper bound or an asymptotic equivalent;
- uniform constants over a stratum or a periodic family;
- a global allocation/coarea formula;
- a posterior selection ratio;
- a new result relative to the literature.

The separately proved inverse-residual inclusion uses an existential local
radius.  The product-slab lower-bound theorem has its own existential tangent
radius.  No checked theorem yet identifies one radius for both claims, so it
would be unsound to advertise a new unconditional R2 sublevel-mass power law
from this particular product slab.

## Paper priority assessment

R2 is useful as a lemma and a proof architecture section in a paper about
finite-dimensional Gaussian inverse geometry.  Alone, a local
`Omega(epsilon^rank)` lower bound follows the standard Laplace/coarea
heuristic and has no verified firstness audit.  It is therefore weaker than
the R4 line as a lead Q2-paper contribution.

R4 currently has a fully checked explicit selection-ratio limit for the
two-contact polynomial model.  It still requires primary-source comparison
and a finite-contact generalization before a novelty claim.  R2 can support
that generalization by explaining the normal-rank lower-bound mechanism, but
does not replace its selection theorem.

## Next proof obligation

To turn R2 into a theorem stronger than the existing round-cell floor, prove
one common-radius statement whose product slab is simultaneously contained in
the COV/density/likelihood cell and the inverse-residual control cell.  Then
the existing `R2LocalSlabPriorMass` and
`R2SublevelEvidenceLowerPower` transfers yield an actual local sublevel and
Gaussian-evidence power law with the same explicitly identified witness.
