# Canonical selected closure-trace boundary ownership atom

## Lean-facing statement and predecessor

Let `U_n = nearLevelCanonicalAllocationSource data ... n` be the **existing**
open canonical source and `S_n = nearLevelCanonicalAllocatedCell data ... n`
its literal least-index disjointification. The predecessors are the source
identity in `P2NSRSNearLevelFrozenGramInterface`, the disjointification
definition in `P2NSRSCountableOwnershipCover`, and the fixed-cell
closure-trace occupancy theorem in
`N2SelectedCellClosureTraceOccupancy20260927`.

The target structural atom is

```
closure S_n ∩ zeroFibre ⊆
  (S_n ∩ zeroFibre)
  ∪ (frontier U_n ∩ zeroFibre)
  ∪ ⋃ k<n, (S_k ∩ zeroFibre).
```

This must use the original noncomputably selected `U_n` and `S_n`, not a new
atlas. Every closure zero point lost by `S_n` is either on the boundary of
its own open source or has an earlier physical owner. The earlier-owner
part is derived by taking the least index of all sources that contain the
point; its index is strictly below `n`.

## Atomic proof steps

1. For any `U : ℕ → Set X`, prove that if `z ∈ U_n` but `z ∉
   disjointifyCover U n`, then some `k<n` has `z ∈ disjointifyCover U k`.
   Use `Nat.find` on the nonempty set of source indices containing `z`.
2. For the actual canonical source, `S_n ⊆ U_n`, so `closure S_n ⊆
   closure U_n`.
3. If `z ∈ closure S_n`, either `z ∈ U_n`, in which case step 1 or
   `z ∈ S_n` applies, or `z ∉ U_n`, in which case `z ∈ frontier U_n`
   because `U_n` is open.
4. Intersect each resulting region with the literal `zeroFibre`. This is an
   ownership incidence statement; no area, Gaussian, or summability claim is
   inferred from it.
5. Define the explicit owner/frontier zero set `T_n` as the right-hand side.
   The fixed-cell F-side compactness theorem then gives, for every `r>0`,
   a `level_n(r)>0` such that
   `S_n ∩ {‖residual‖ < level_n(r)} ⊆ Metric.thickening r T_n`.
   This keeps the actual physical cell and the earlier-owner terms visible.

## Failure gate for owner `G_q` charging

The union of earlier zero owners may have large or infinite multiplicity
when used separately for every later cell. The source-frontier term is also
not part of the allocated zero-section area budget, and a frontier can
carry positive tangent Hausdorff measure. Thus the structural inclusion
does not itself give a countable charge. A valid next quantitative atom must
derive from F and the selected open sources either:

- a uniform, epsilon-scale finite-multiplicity/incidence estimate for the
  off-fibre neighborhoods of these earlier owners and source frontiers; or
- a one-time physical transport in a common frame that integrates their
  overlap without per-cell duplication.

The precise check is a finite-noise estimate on the *same* `S_n` with a
summable error derived from intrinsic owner `G_q`. A mere pointwise
membership in an earlier owner, or a separately postulated summable
coefficient, fails this gate. The rectangle countermodel in
`N2BorelAllocatedBoundaryIncidenceCountermodel20260927` realizes the
earlier-owner case and shows why the later cell's own zero-section charge
can vanish while its finite-noise mass stays positive.

More sharply, any proposed noise-uniform `epsilon^(-q)` Gaussian tail bound
must also suppress the *matching-scale physical sublevel occupancy*:
`epsilon^(-q) μ(tail_N ∩ {‖residual‖≤epsilon})`. The converse inequality in
`N2RestrictedSublevelGaussianTail20260926` proves this necessary condition.
The present `level_n(r)` result gives no lower bound uniform over the
infinite index tail, and the incidence set `T_n` may charge the same earlier
zero owner repeatedly. Those are the two precise quantitative premises
still missing from an owner `G_q` summation.

## Status

`N2CanonicalSelectedBoundaryOwner20260927.lean` passes the focused check

```
lake env lean Research/NoiseSelectedRectification/N2CanonicalSelectedBoundaryOwner20260927.lean
```

The generic least-index lemma, the actual canonical closure-zero incidence,
and the explicit finite-noise thickening statement print only `propext`,
`Classical.choice`, and `Quot.sound`; none has `sorryAx`. Structural ownership:
passed. Quantitative countable owner `G_q` charge: open.
