# Cross-pivot live normal Gram continuity on fixed-rank loci

Status: **proved for arbitrary fixed derivative rank**, including
rank-deficient loci and changes of the canonical pivot pattern.

Source: `P2ConstantRankNormalGramContinuity.lean`.
Blueprint: `todo/G2_CONSTANT_RANK_NORMAL_GRAM_CONTINUITY_BLUEPRINT_20260913.md`.
Log: `todo/G2_CONSTANT_RANK_NORMAL_GRAM_CONTINUITY_CHECK_20260913.log`.

## Actual endpoint

For an actual `NSRSFibreSkeleton data` with
`HasCleanStratumCompatibility data`, the module proves:

```text
continuousOn_dataNormalGram_on_rank_locus:
  ContinuousOn data.normalGram {x | data.normalRank x = r}

continuousOn_reciprocal_dataNormalGram_on_rank_locus:
  ContinuousOn (fun x => (data.normalGram x)⁻¹)
    {x | data.normalRank x = r}
```

The compatibility assumption is used through its C2 component; C1 continuity
of `DF` suffices for the general theorem. The derivative-derived rank and
normal Gram are the existing project definitions. Nonzero Gram is derived
from the existing injectivity of the actual canonical normal restriction.
No kernel equality, chosen continuous normal frame, fixed canonical pivot,
or assumed normal-Gram continuity is a hypothesis.

## Proof that avoids gluing Borel cells

The stronger operator theorem applies to any continuous family
`A : T → E →L[ℝ] F` between fixed finite-dimensional real inner-product
spaces, with an arbitrary topological parameter space `T`.

At a base `a`, let `Nₐ = ker(Aₐ)ᗮ` and let `Bₐ` be the actual restriction
of `Aₐ` to `Nₐ`. Define the fixed-domain family

`Cₜ = Aₜ.adjoint ∘ Bₐ : Nₐ → E`.

1. `Cₜ` is continuous and its image lies in the actual `Nₜ`, using the
   adjoint-range characterization of the normal space.
2. `Cₐ` is injective, from `ker(Aₐ.adjoint ∘ Aₐ) = ker(Aₐ)` and injectivity
   of the canonical normal restriction.
3. For fixed source and target spaces, normDet is the square root of the
   adjoint-composition determinant, hence continuous. Therefore
   `normalGramFactor Cₜ > 0` on a genuine neighborhood of `a`.
4. On the fixed-rank locus, `dim Nₜ = dim Nₐ`. Injectivity of `Cₜ` and its
   range inclusion imply `range Cₜ = Nₜ` on that neighborhood.
5. `LinearMap.normDet_comp` now gives the exact identity

   `liveGram(Aₜ) = normalGramFactor(Aₜ ∘ Cₜ) / normalGramFactor(Cₜ)`.

   Its numerator and denominator are continuous quantities on fixed-domain
   operator spaces, and the denominator is nonzero at the base. Local
   equality with this quotient yields `ContinuousWithinAt` on the fixed-rank
   locus at every base, hence `ContinuousOn` on that locus.

This never glues the earlier Borel pivot cells. It also works for rank zero
with the project's existing zero-dimensional normDet convention.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2ConstantRankNormalGramContinuity.lean
```

The final check exits 0. Seven transitive axiom inspections, including the
two actual NSR-S field endpoints, report only `propext`, `Classical.choice`,
and `Quot.sound`. No `sorryAx` or extra axiom occurs. `git diff --check`
passes.

The new result removes the previous cross-pivot continuity gap on a
fixed-rank locus. It does not assert continuity across rank changes, provide
a uniform Gram lower bound on a noncompact set, or prove normal-tube COV,
coarea, physical-cell budgets, or posterior limits. To apply the theorem on
a named stratum, its points must have the stated constant derivative rank;
the theorem does not infer such a rank condition from the stratum label.
