# Same-allocation subcell limit interface (2026-09-25)

`P2ActualPhysicalAllocationSubcellLimit20260925.lean` adds the kernel-checked
lemma `tendsto_normalized_setIntegral_of_subset`.  Given a measurable full set
`S`, a measurable allocation subcell `A ⊆ S`, integrability on `A` and the
literal remainder `S \ A`, a normalized limit on `S` plus normalized remainder
vanishing implies the same normalized limit on `A`.

The remainder is definitionally `S \ A`; the proof derives the exact union
identity and AEDisjointness, so no hidden decomposition premise remains.  The
lemma checks with `lake env lean` and uses only `propext`, `Classical.choice`,
and `Quot.sound`.

This is an analytic same-allocation interface.  It does not assert that the
N1 allocation cell is a full physical rectangle, nor does it prove the
remainder vanishing; those remain explicit geometric/analytic obligations.
