# G1-2 compact-core to near-level geometry audit

Status: conditional core transfer is available by elementary set operations;
the API does **not** derive the finite physical-rectangle family from the
current pointwise local theorem, and it cannot promote a core-only cover to a
cover of the full allocated source head.

## Exact checked APIs

1. `VPSP.P2NSRSIntrinsicGqBudget.exists_compact_stratum_core_and_finset_canonical_source_head`
   (`P2NSRSIntrinsicGqBudgetHead.lean`) produces a compact `K`, with
   `K subset data.stratum alpha`, and a finite `head` satisfying
   `K subset canonicalSourceHeadRegion data hclean howner head`.
   The multi-stratum version is
   `exists_finite_stratum_cores_and_common_canonical_source_head`.

2. `VPSP.P2NSRSNearLevelPhysicalAllocation.zeroFibre_subset_nearLevelCanonicalAllocatedRegion`
   (`P2NSRSNearLevelPhysicalAllocation.lean`) puts every zero-fibre point in
   the measurable promoted near-level allocation; its measurability is
   `measurableSet_nearLevelCanonicalAllocatedRegion`.

3. `VPSP.P2NSRSFiniteSourceHeadRefinement.measurableSet_nearLevelAllocatedSourceHead`
   defines and proves Borelness of

   ```text
   H = nearLevelCanonicalAllocatedRegion intersect canonicalSourceHeadRegion(head).
   ```

   Hence a compact core from (1) lies in `H`: its stratum containment gives
   zero-fibre containment, (2) gives allocation containment, and (1) gives
   source-head containment.

4. `VPSP.P2NSRSFiniteSourceHeadRectangleRefinement
   .finite_sourceHead_refines_to_disjoint_borel_rectangles` is a checked
   reassembly theorem for `H`, but takes as a premise

   ```text
   H subset union_n rectangle n.
   ```

   It then supplies Borel, pairwise-disjoint pieces, each contained in its
   original rectangle, and a literal finite-union equality.

5. `VPSP.P2ActualPhysicalChargePrelude
   .exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge` supplies
   an F-derived positive-radius closed normal/tangent rectangle at one
   literal stratum point.  Its conclusion is pointwise existential.  It has
   no Borel-family selector, no openness certificate for a family of such
   rectangles, and no finite-subcover conclusion.

The source-head refinement module and its existing evidence file explicitly
state the same boundary: the rectangle cover is an input because the local
rectangle API does not derive a finite cover of an ambient source head.

## What can be transferred now

Assume externally supplied finite Borel rectangles `R n`, supported below
`N`, that cover the compact core `K`.  Define

```text
B = H intersect (union_n R n).
```

Then `B` is measurable, `K subset B`, and `B subset union_n R n`; therefore
the same finite rectangles cover a measurable ambient region inside the
promoted near-level allocation.  This is a direct consequence of items
(1)--(3), Borel closure under finite/countable union and intersection, and
the supplied core cover.  It needs only a small packaging lemma if a named
API is wanted.

This is deliberately weaker than reassembling `H`: `B` can omit every part
of the allocated source head outside the rectangle union.  The existing
finite reassembly theorem applies only after the stronger cover of `H` is
available.

## Smallest missing claim

The first non-bookkeeping missing claim is a finite-cover extraction theorem
for the *compact core*, with the actual local rectangle shape:

```text
K subset zeroFibre and IsCompact K
  -> exists N R,
       (forall n, MeasurableSet (R n)) /
       (forall n, N <= n -> R n = empty) /
       K subset union_n R n /
       (forall n < N, R n is the physical rectangle yielded by the
         local F-derived rectangle construction at a zero-fibre point).
```

To use `finite_sourceHead_refines_to_disjoint_borel_rectangles` on the full
head, this must be strengthened separately to `H subset union_n R n`.  That
strengthening does not follow from a cover of `K`; it requires either a
definition of the intended restricted ambient head as `B` above, or an
ambient-neighborhood/exhaustion theorem.

## Falsification test

Reject any attempted lemma whose hypotheses contain only `K subset union R`
but whose conclusion is `H subset union R`.  It already fails in bare set
theory, before NSR-S geometry:

```lean
open Set

example : ¬ (∀ (K H : Set ℝ) (R : ℕ → Set ℝ),
    K ⊆ ⋃ n, R n → H ⊆ ⋃ n, R n) := by
  intro h
  let R : ℕ → Set ℝ := fun n => if n = 0 then Set.Ioo (-1 : ℝ) 1 else ∅
  have hK : ({0} : Set ℝ) ⊆ ⋃ n, R n := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_iUnion.2 ⟨0, by simp [R]⟩
  have hH := h ({0} : Set ℝ) Set.univ R hK
  have htwo : (2 : ℝ) ∈ ⋃ n, R n := hH (Set.mem_univ (2 : ℝ))
  rcases Set.mem_iUnion.1 htwo with ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst n
    norm_num [R] at hn
  · simp [R, hn0] at hn
```

The final two branches reduce respectively to `2 < 1` and membership in the
empty set.  A project-level candidate must therefore either construct `B` and
prove only core coverage, or add an actual hypothesis/proof that rectangles
cover the entire chosen ambient head.

Validation: `lake env lean
Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRectangleRefinement.lean`
from the Lake root passed on 2026-09-14 and reported only `propext`,
`Classical.choice`, and `Quot.sound` for the refinement theorem.
