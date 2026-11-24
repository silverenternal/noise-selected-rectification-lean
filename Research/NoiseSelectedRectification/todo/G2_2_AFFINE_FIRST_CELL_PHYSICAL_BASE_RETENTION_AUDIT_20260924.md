# G2-2 affine first-cell physical-base retention audit (2026-09-24)

## Constructor audit

`exists_parameterized_actualSlice_zeroFibre_area_assembly` defines
`B = disjointifyCover U`.  The concrete affine continuous-floor constructor
then assigns `anchored.ambientCell := B` without retaining `U`, openness of
`B 0`, or membership of `center 0` in `B 0`.

At the earlier refined-cover stage these facts are provable, not assumptions:

```text
disjointifyCover U 0 = U 0
IsOpen (disjointifyCover U 0)
center 0 ∈ disjointifyCover U 0.
```

The new Lean theorem replays the actual refined-cover constructor and exports
the last two facts together with all its former cover, measurability,
disjointness, and containment conclusions.

## Same-object audit

The downstream shrinking theorem uses the same allocation `A`, label `i`,
centre, selected chart, selected physical square, inverse window, actual slice,
and retained area radius.  It takes one neighbourhood intersection before
selecting the square, so no independently chosen cells are later identified.

Physical-base containment follows from full square containment in
`ambientCell i` by preserving the literal `forward = target` predicate.  The
base-footprint image is then pulled back using the exact inverse-window proof.

## Status boundary

The label-zero open/centred fact is proved at the concrete cover stage and the
physical-base containment theorem is proved for any packaged allocation that
retains it.  The current affine allocation theorem still discards this fact
during packaging, so a theorem about its presently returned existential `A`
cannot yet invoke the consumer without replaying or strengthening that
constructor.

General-label promotion is false.  The formal repeated-cover countermodel and
the existing boundary-point obstruction show why.

Canonical same-child incidence remains conditional on an explicit
`AnchoredCanonicalSliceBridge`; the canonical disjoint cover can also split a
local anchored image, so cover reassembly is insufficient.

