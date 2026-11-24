# G2-3 restricted-sequence BL observable evidence (2026-09-19)

## Claim

`G2_3RestrictedSequenceBLObservable20260919.lean` proves a concrete
measure-level sequence atom. Let `law` be a finite measure on a Borel metric
space, and let `A n` be measurable sets. For every unit bounded-Lipschitz test,
if the real mass of `law.restrict (A n)ᶜ` tends to zero, then

```text
∫ test d law - ∫ test d (law.restrict (A n)) → 0.
```

## Proof certificate

The file first proves the exact mass identity
`tail n univ + head n univ = law univ` for every `n`. It then defines
`head n = law.restrict (A n)` and `tail n = law.restrict (A n)ᶜ`.
`Measure.restrict_compl_add_restrict` gives the
exact decomposition `law = head n + tail n`; finite-law instances provide all
head, tail, norm, constant-one, and law-side integrability obligations through
the bounded-observable corollaries. It then applies the kernel-checked
sequence reassembly theorem `G2_3SequenceBLObservableReassembly20260919`.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/G2_3RestrictedSequenceBLObservable20260919.lean
```

The declaration reports only `propext`, `Classical.choice`, and `Quot.sound`
axioms; no `sorryAx` is present.

## Scope boundary

This is a fixed-law measurable restriction theorem. It does not prove that an
NSR-S finite head is a restriction to an actually allocated geometric region,
does not construct the NSR-S head, and assumes rather than derives the tail
mass limit. G2-3 therefore remains `in_progress`.
