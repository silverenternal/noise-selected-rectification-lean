# N1 refined owned-global closure: next-atom audit (2026-09-24)

## Scope

This audit concerns only the active second-stage affine/general N1/G2
programme.  QTDS, the rejected/transferred JMAA paper, R4, R7 and their
manuscript or journal gates are preceding-stage records and are not inputs to
the dispositions below.

The audit starts after the registered refined chain:

- `N1AffineCountableC1LiveCoreTubeCover20260924`;
- `N1AffineC1LiveTripleOwnedGlobalInstantiation20260924`;
- `N1AffineC1LiveTripleOwnedPositiveMassClosure20260924`.

That chain already supplies the literal refined active/inactive family,
least-index owned cells, termwise restricted live COV, finite corrected-mass
`tsum`, a positive owned component, both normalized probability sums and the
dependent-Sigma piecewise pushforward.

## Disposition of older open rows

| Older 00→05 wording | Disposition after refined closure | Evidence/reason |
| --- | --- | --- |
| Produce a cover-aware pair-indexed C1 family | **superseded** | Refinement is performed before Lindelöf extraction, then least-index ownership is applied to that exact refined family. |
| Find a uniform correction constant or summable `M_i * rawMass_i` | **obsolete for the active route** | The refined corrected restrictions are directly dominated by Gaussian-prior budgets on the same pairwise-disjoint owned cells. |
| Construct a common target for cell-dependent selected products | **superseded** | The registered dependent-Sigma target gives measurable embeddings and disjoint tag fibres. |
| Produce pair-specific centres and an all-child tube family | **superseded** | Active refined triples retain the literal old-row/external-child/local-number data and exact all-child COV. |
| Instantiate the owned-restriction caller and prove positivity | **passed** | The refined global instantiation and first-nonempty ownership closure discharge termwise COV, finiteness and positivity. |
| Instantiate the older full-cell caller with `owned = P.cell` | **retired** | Inactive owned cells are empty while every positive-radius COV cell is nonempty; active overlap also shrinks cells. |
| Infer selected-source naturality of the opaque strict-IFT choice | **retired as an inference** | Typed source nonuniqueness is already proved.  It is not a dependency of the refined explicit owned route. |

These rows may remain in chronological ledgers as historical states, but they
must not be counted as current missing atoms.

## Genuinely open boundary

The registered global theorem normalizes a sum of termwise measures

```text
sum_i ((P_i.correctedExplicitCellMeasure prior epsilon).restrict owned_i).
```

It does not yet identify this sum with one pre-existing physical numerator
restricted to one named physical support.  Consequently the phrase “global
posterior” is currently exact only for the assembled owned-tube sum.

There are two separate questions:

1. **Same-density reassembly.** Is the sum exactly the common ambient
   Gaussian-likelihood numerator restricted to the union of the owned refined
   tubes?  This is an algebraic/measure-theoretic atom and is immediately
   provable.
2. **Intended-domain coverage.** Is that tube union the whole physical domain
   required by the paper, or does its complement have zero common numerator
   mass?  No current theorem supplies this.  The existing cover theorem says
   only that the one-dimensional safe core cross-images lie inside the union
   of two-dimensional tubes.  It cannot imply whole-plane or whole-numerator
   coverage.

The second question must not be hidden inside the first.

## Hardest immediately provable atom

Create a module tentatively named

```text
N1AffineC1LiveOwnedGlobalPhysicalNumeratorReassembly20260924.lean
```

and define the cell-independent ambient numerator

```lean
def affineAmbientGaussianLikelihoodNumerator
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure Plane :=
  (volume : Measure Plane).withDensity fun z =>
    ENNReal.ofReal
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
```

The target declarations should be, in dependency order:

1. **Owned/candidate union equality**

   ```text
   ⋃ i, affineC1LiveCoreTubeOwnedCell ... i
     = ⋃ i, affineC1LiveCoreTubePairCandidate ... i.
   ```

   This is the generic `iUnion_pairOwnedC1Cell` theorem on the exact refined
   candidate family.

2. **Core coverage by owned tubes**

   ```text
   ⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
     ⊆ ⋃ i, affineC1LiveCoreTubeOwnedCell ... i.
   ```

   Reindex the registered refined triple cover through
   `encodeAffineC1LiveCoreTubeTriple` and use declaration 1.  This is still a
   set containment from the zero fibre into the physical tube union; state no
   ambient a.e. conclusion here.

3. **Termwise common-numerator restriction**

   ```text
   ((affineC1LiveCoreTubeTotalCOVData ... i)
       .correctedExplicitCellMeasure prior epsilon).restrict owned_i
     = (affineAmbientGaussianLikelihoodNumerator prior epsilon).restrict owned_i.
   ```

   Use `correctedExplicitCellMeasure_eq_physical`, the already proved
   `owned_i ⊆ (P_i).cell`, and restriction/with-density commutation.  The key
   literal audit is that `AffineAlignedNormalTubeCOVData.physicalWeight`
   contains no field of `P_i`; it is definitionally the displayed common
   density.

4. **Exact countable reassembly**

   ```text
   Measure.sum (fun i =>
       ((P_i.correctedExplicitCellMeasure prior epsilon).restrict owned_i))
     = (affineAmbientGaussianLikelihoodNumerator prior epsilon).restrict
         (⋃ i, owned_i).
   ```

   Rewrite every component using declaration 3, then apply
   `Measure.restrict_iUnion` to the already registered measurable,
   pairwise-disjoint owned cells.

5. **Normalized-source replacement**

   Rewrite the source probability law and piecewise pushforward in
   `affineC1LiveCoreTube_ownedRestriction_global_COV_without_hpos` using
   declaration 4.  This yields an exact posterior statement on the named
   refined-tube union without changing any target measure, map or index.

This atom is stronger than another wrapper around the existing sum: it
identifies every summand with restrictions of one literal physical measure
and reassembles that measure exactly.

## Remaining obstruction after this atom

Even after declaration 5, an unconditional whole-space physical posterior
would require one of the following new statements on the same common
numerator `μ`:

```text
⋃ i, owned_i = Set.univ
```

or the weaker and sufficient

```text
μ ((⋃ i, owned_i)ᶜ) = 0.
```

Neither follows from

```text
⋃ p, coreCrossImage p ⊆ ⋃ i, owned_i
```

or from `H¹`-a.e. coverage of the zero fibre: the numerator is
two-dimensional and the tubes extend off the zero fibre.  If the intended
paper theorem only concerns the selected tube union, name that support in the
statement.  If it concerns the whole plane or another physical region, prove
the corresponding set equality or numerator-null complement as a separate
geometric atom.

## Next ordering

1. Prove the common-numerator reassembly module above.
2. Freeze the exact intended physical support in the theorem statement.
3. Attempt the matching support equality/null-complement proof.
4. Only after affine support closure, generalize the construction to the
   noncompact nonlinear/rank-stratified setting.

No current evidence licenses skipping step 2 by calling the refined tube sum
the whole-space posterior.
