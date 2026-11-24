# G2-2 cross-cell bridge blueprint (2026-09-17)

## Status

`priority` unchanged. G2-2 stays `in_progress` on the same gate it has held
since the own-trace route was retired. This blueprint is a **blueprint-only**
note: it does not promote any new `.lean` source, does not edit
`scripts/NSRTrustedBoundary.lean`, does not edit
`Research/NoiseSelectedRectification/todo/05_execution_ledger.md`, and does
not claim G2-2 closed, NSR-S proved, or the cross-cell physical-base
redistribution extended to a global countable summation. It records the
current open obligations between the already-kernel-checked finite
cross-cell redistribution interface
(`P2CrossCellPhysicalBaseRedistributionSufficient.lean`) and the still-open
countable summation + literal `sliceCharge` accounting that G2-2 needs.

The single sharp question answered here is: *what exactly is missing
between a finite sufficient condition that re-charges each physical piece
to an arbitrary owner's base, and an NSR-S-geometric statement that actually
closes G2-2?*

## 起点 (predecessor state)

The following predecessor modules / blueprints / audit notes are loaded as
the starting point. Each is named with its absolute path so the gate order
can be re-checked without re-reading this file.

- `Research/NoiseSelectedRectification/P2CrossCellPhysicalBaseRedistributionSufficient.lean`
  — finite sufficient interface. `lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges`
  takes a `Finset I`, pairwise-disjoint measurable `piece : I → Set (A × T)`,
  a common measurable `normalWindow : Set A`, per-piece measurable
  `basePortion : I → Set T`, an owner map `owner : I → J`, a weight envelope
  `weight ≤ normalEnvelope a * baseWeight t` on every
  `normalWindow ×ˢ basePortion i`, a finite `normalCharge`, and a per-owner
  base-budget inequality. It returns
  `∫⁻ weight ≤ normalCharge * ∑ ownerCharge j`. **Status (passed)**. This is
  the finite lemma, not a derived G2-2 theorem.
- `Research/NoiseSelectedRectification/todo/G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`
  — full falsification of an arbitrary-Borel allocated-cell statement using
  `Bhat = [1,2] × [0,1]` over `a0 = 0`, plus the four-step product /
  section / COV / Hausdorff bridge required to apply the section-controlled
  lemma on a physical piece. **Status (blueprint, in_progress)**.
- `Research/NoiseSelectedRectification/todo/G2_2_RESTRICTED_SINGLE_CHART_COMPACT_CORE_AUDIT_20260915.md`
  — single-chart compact-core audit. Confirms the
  `P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`
  target is a real local atom, and that the promoted least-index cells
  (`nearLevelCanonicalAllocatedCell`) do **not** derive
  `cell = Xi '' Bhat`, `Bhat ⊆ N × T0`, `T0 = {t | (a0,t) ∈ Bhat}`, or any
  one-time-charge map. **Status (audit, in_progress)**.
- `Research/NoiseSelectedRectification/todo/05_execution_ledger.md`
  lines around the entries at 4497, 4523, 4531, 4547, 4604 — the running
  record of finite physical-base one-time charge, finite product-saturated
  one-time budget, canonical physical-tail reassembly, same-cell charge
  countermodel, and the finite cross-cell redistribution interface. All
  close only with explicit geometric premises supplied. **Status (ledger)**.
- `Research/NoiseSelectedRectification/todo/G2_2_OWNER_MAP_INTERFACE_BLUEPRINT_20260913.md`
  — promotes `nearLevelCanonicalAllocationLabel : ℕ → ι` as a documented
  owner candidate; notes the proof obligation that cell-to-`G_q` bound and
  finite-multiplicity control remain kernel-unproved. **Status (blueprint)**.

## Sufficient → 一般 的 gap

`P2CrossCellPhysicalBaseRedistributionSufficient.lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges`
is **explicitly** a sufficient interface, not a NSR-S theorem. Calling it
"sufficient" here means: given all of the following as explicit hypotheses,
the inequality holds. None of these are derivable from the
`NSRSFibreSkeleton` data alone:

1. The choice of a **finite** `Finset I` of physical pieces — the
   G2-2 caller needs either an exhaustion of an ambient source head
   or a countable Borel cover; the lemma does not produce one. The
   `PeriodicIsolatedCountableCrossCellRedistribution.lean` model class lifts
   `tsum`, but the general NSR-S countable cover is unproved.
2. A common measurable **normalWindow** shared by every piece and a
   measurable **basePortion** `i` per piece — both of these are the
   section-control witnesses; they are exactly the hypotheses the
   2026-09-14 falsification rejected for an arbitrary Borel product
   subcell. The blueprint therefore needs them to be **derived** from
   the finite-head rectangle refinement + chart-`Xi` image decomposition,
   not assumed.
3. A **measurable** `owner : I → J` together with the per-owner base-budget
   inequality `∑ (i in owner_fibre j) ∫⁻ baseWeight ≤ ownerCharge j` — this
   is the single-use-charge map; the only currently available candidate is
   `nearLevelCanonicalAllocationLabel`, but the per-owner base-budget
   inequality is not derived and not even finite-multiplicity controlled
   except under the registered `sum_ownerFiber_budget_le_mul` premise.
4. A `normalCharge` upper bound on the **shared** normal envelope — the
   G2-2 caller needs a uniform `epsilon^q`-scaled bound that does not
   double-charge normal mass across pieces; the finite lemma localizes per
   piece but does not provide a uniform global normal budget on an ambient
   allocated region.
5. The transition from the finite `Finset I` case to a **countable**
   summation (`tsum`) of the head bounds, plus a uniform absolute- or
   summable-tail hypothesis for the omitted portion. The finite lemma
   carries no `tsum` premise, and `P2PeriodicIsolatedCountableCrossCellRedistribution.lean`
   is a scoped periodic model, not a general derivation.

The minimal "一般" statement G2-2 needs is therefore a theorem with the
following structure:

```text
for every n : Nat, a finite Borel head I_n of allocated cell n,
  the finite cross-cell redistribution lemma applies with explicit
  owner, normalWindow, basePortion, weight envelope, normalCharge,
  and ownerCharge j hypotheses;
  and the union of those heads exhausts the allocated cell up to a
  residual null / explicit gap set;
  and the resulting normalCharge * sum ownerCharge bounds are summable
  in n with the literal G_q budget.
```

Until that exhaustion + uniform-budget bridge is derived, the finite
interface cannot be promoted to a NSR-S theorem; the gap is **not**
in the finite integration step, it is in (a) deriving the section-control
witnesses from the chart-`Xi` image of the allocated cells, (b) deriving
the per-owner base-budget inequality from
`HasClosedGridIntrinsicGqBudget` for `owner = nearLevelCanonicalAllocationLabel`,
and (c) passing from a finite head to a countable union without losing the
single-use-charge property.

## 下一步候选原子

The three candidate atoms below are intentionally **bounded**: each is a
proposition whose statement fits on one Lean screen, each has a precise
predecessor, each has a warrant reason rooted in the gap above, and each
has a sharp retirement condition.

### Atom C1 — derived finite-head section-control witness

- **Exact Lean statement (target shape)**:
  ```lean
  theorem exists_finiteHead_sectionControlled_reassembly
      {data : NSRSFibreSkeleton}
      (n : Nat) (hcell : n ∈ data.headIndex)
      (head : Finset data.subCellIndex)
      (hpiece_disjoint : (head : Set _).PairwiseDisjoint
          (fun i => data.allocatedCellSubcell (n, i)))
      (hsource : (⋃ i ∈ head, data.allocatedCellSubcell (n, i))
          ⊆ data.ambientSourceHead n) :
      ∃ (Ihead : Finset data.subCellIndex) (Xi : data.subCellIndex → ...)
        (normalWindow : Set A) (basePortion : data.subCellIndex → Set T)
        (hMeas_N : MeasurableSet normalWindow)
        (hMeas_base : ∀ i ∈ Ihead, MeasurableSet (basePortion i))
        (hSection : ∀ i ∈ Ihead, ∀ a ∈ normalWindow,
            {t | (a, t) ∈ Xi.symm '' data.allocatedCellSubcell (n, i)}
              ⊆ basePortion i)
        (hOwner : ∀ i ∈ Ihead, owner i = data.canonicalAllocationLabel n),
        (⋃ i ∈ Ihead, data.allocatedCellSubcell (n, i))
          = ⋃ i ∈ Ihead, Xi i '' (Xi i).symm '' data.allocatedCellSubcell (n, i)
        ∧ (∀ i ∈ Ihead, (Xi i).symm '' data.allocatedCellSubcell (n, i)
              ⊆ normalWindow ×ˢ basePortion i)
  ```
- **Predecessor**: passed finite-head rectangle refinement (`P2ActualPhysicalChargePrelude`
  `exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`),
  passed finite cross-cell redistribution interface
  (`P2CrossCellPhysicalBaseRedistributionSufficient.lintegralOn_finite_crossCellRedistributedPieces_le_ownerCharges`),
  `G2_2_RESTRICTED_SINGLE_CHART_COMPACT_CORE_AUDIT_20260915.md` (audit on
  what the compact-core atom derives).
- **warrant_reason**: the finite lemma already accepts
  `piece ⊆ normalWindow ×ˢ basePortion`; the missing derivation for the
  allocated-cell route is the `Xi`-image representation plus the
  section-control witness. Until this witness is produced **from**
  `nearLevelCanonicalAllocatedCell` and the F-derived `Xi`, every call
  site will be either a circular hypothesis or a manual wrapper.
- **Retirement condition**: a single explicit instance of the witness
  must be produced for one `n : Nat` with `hcell : n ∈ headIndex` using only
  the registered `nearLevelCanonicalAllocatedCell` and `chosenCanonicalSourceIndex`
  data, and its Lean source must appear in
  `scripts/NSRTrustedBoundary.lean` and kernel-check with only
  `propext`, `Classical.choice`, `Quot.sound`. If it cannot be produced
  with those premises alone, this atom retires to `blocked` and the bridge
  must be rerouted.

### Atom C2 — per-owner base-budget inequality derived from `G_q`

- **Exact Lean statement (target shape)**:
  ```lean
  theorem sum_ownerFiber_baseWeight_le_ownerGqBudget
      {data : NSRSFibreSkeleton}
      (j : data.ι) (head : Finset Nat)
      (hOwner : ∀ n ∈ head, data.nearLevelCanonicalAllocationLabel n = j)
      (hChart : ∀ n ∈ head, ∃ r > 0, ...)
      (hLocalBase : ∀ n ∈ head,
          (∫⁻ t in data.localActualBaseSlice (n, j), data.baseWeight t ∂nu)
            ≤ data.closedGridIntrinsicGqStratumMass data.Gq j) :
      (∑ n ∈ head,
          ∫⁻ t in data.localActualBaseSlice (n, j), data.baseWeight t ∂nu)
        ≤ data.closedGridIntrinsicGqBudget data.Gq j * (head.card : ℝ≥0∞)
  ```
- **Predecessor**: passed owner-multiplicity conditional atom
  (`P2NSRSOwnerMultiplicity.sum_ownerFiber_budget_le_mul`),
  passed actual-slice area identity
  (`P2NSRSActualZeroSlicePhysicalBaseArea`),
  `G2_2_OWNER_MAP_INTERFACE_BLUEPRINT_20260913.md` (documents the open
  per-cell `G_q` obligation).
- **warrant_reason**: the cross-cell redistribution interface requires
  `∑ i ∈ owner_fibre j baseMass ≤ ownerCharge j`. Without an inequality
  that ties `ownerCharge j` to `closedGridIntrinsicGqBudget data.Gq j`,
  the cross-cell bound cannot be charged to `HasClosedGridIntrinsicGqBudget`,
  and the literal `sliceCharge` transfer is impossible.
- **Retirement condition**: a single explicit `j : ι` and `head : Finset Nat`
  with `head.card ≤ K` and `K` derived from `chosenCanonicalSourceIndex`
  multiplicity must produce the inequality with only the registered
  assumptions. If the per-cell `hLocalBase` cannot be derived from
  `HasClosedGridIntrinsicGqBudget`, the atom retires to `blocked` and
  the entire per-owner route must be rerouted through the
  `localActualBaseSlice`-independent countable aggregation.

### Atom C3 — finite-head → countable summation with uniform normal budget

- **Exact Lean statement (target shape)**:
  ```lean
  theorem tsum_crossCell_redistribution_le_ownerCharges_tsum
      {data : NSRSFibreSkeleton}
      (heads : Nat → Finset data.subCellIndex)
      (hCover : ∀ n, (⋃ i ∈ heads n, data.allocatedCellSubcell (n, i))
                   = data.nearLevelCanonicalAllocatedCell n)
      (hSumDisjoint : Pairwise (fun m n =>
          Disjoint (⋃ i ∈ heads m, data.allocatedCellSubcell (m, i))
                   (⋃ i ∈ heads n, data.allocatedCellSubcell (n, i))))
      (hNormalBudget : ∀ n, (∫⁻ a in data.normalWindow, data.normalEnvelope a ∂mu)
                            ≤ data.normalChargeBudget n)
      (hSumCharge : Summable (fun n => data.normalChargeBudget n))
      (hOwner : ∀ n i, ... = data.canonicalAllocationLabel n)
      (hOwnerBudget : ∀ j,
          (∑' n, ∑ i ∈ (heads n).filter (fun i => hOwner n i = j),
            data.localBaseMass (n, i)) ≤ data.ownerChargeBudget j)
      (hOwnerSum : Summable (fun j => data.ownerChargeBudget j)) :
      (∫⁻ p in ⋃ n, ⋃ i ∈ heads n, data.allocatedCellSubcell (n, i),
          data.weight p ∂(mu.prod nu))
        ≤ (∑' n, data.normalChargeBudget n) * (∑' j, data.ownerChargeBudget j)
  ```
- **Predecessor**: passed periodic countable cross-cell model
  (`P2PeriodicIsolatedCountableCrossCellRedistribution.lean`),
  passed ENNReal physical-tube reassembly
  (`P2G1_2ENNRealPhysicalTubeReassembly.lean`),
  passed canonical-slice-tail-transfer conditional atom
  (`P2NSRSCanonicalSliceTailTransfer.lean`),
  passed countable physical-base area assembly
  (`P2NSRSCountablePhysicalBaseAreaAggregation.lean`).
- **warrant_reason**: even after atoms C1 and C2 succeed per cell, the
  G2-2 caller needs to pass from a finite `Finset I` bound to a countable
  `tsum` over `n : Nat`. This requires a uniform normal budget plus a
  summable owner-charge series; neither is currently derived for general
  NSR-S. Without this step, the cross-cell bound cannot be charged to a
  single `HasClosedGridIntrinsicGqBudget` and the literal
  `P2NSRSCanonicalSliceTailTransfer` consumer remains blocked.
- **Retirement condition**: the atom must produce a countable reassembly
  bound on the actual `nearLevelCanonicalAllocatedCell` union with only
  the registered premises; the summability of `normalChargeBudget` and
  `ownerChargeBudget` must be **derived** from `HasClosedGridIntrinsicGqBudget`
  + `chosenCanonicalSourceIndex` finiteness. If summability cannot be
  derived from those alone, the atom retires to `blocked` and the
  countable summation step must be rerouted through a
  periodic-ambient tail lemma instead.

## 反例 / 失败模式

The 2026-09-14 falsification in
`todo/G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`
is the canonical finite failure. The new failure mode worth recording here
is the **countable-cell intersection** failure mode, which is the one the
finite cross-cell interface does not catch:

- **Setup.** `A = R`, `T = R`, `a0 = 0`. Let
  `R_n = (1/(n+2), 1/(n+1)) × [0,1]` for `n : Nat`. Each `R_n` is a
  Borel rectangle contained in `(0, 1) × [0,1]`. Each `R_n`'s base section
  at `a0 = 0` is empty (since `0 ∉ (1/(n+2), 1/(n+1))`), so every
  `piece n` is contained in a normal window that does not contain `a0`.
- **Failure.** `⋃ n, R_n ⊂ (0, 1) × [0,1]` has positive ambient volume
  and is Borel, so it can be expressed as a countable disjoint union of
  Borel rectangles. For each `R_n` the cross-cell redistribution interface
  must either (i) pick an `owner` so that `R_n ⊆ N_n × T_n` with
  `N_n` a normal window missing `a0` — in which case the
  `normalEnvelope`-side `epsilon^q` scaling at `a0` is zero and the bound
  is degenerate — or (ii) re-charge the piece to a different owner's base,
  but then the literal `sliceCharge` accounting at `a0` is never charged
  and the `HasClosedGridIntrinsicGqBudget` inequality cannot be closed.
- **Verification.** The same check that validates
  `no_ownSlice_domination_of_empty_slice` (in
  `Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean`)
  applies here: a finite number of pieces with empty `a0`-section is
  sufficient to falsify any proposed literal-slice bound. The countable
  variant shows that no finite multiplicity control rescues the
  statement; only a derived cross-cell owner label with the same `a0`
  can rescue it. This is precisely why atom C2 above binds the per-cell
  base section to the literal `a0` of `owner = j`.
- **Recovery condition.** The owner label must be derived from
  `chosenCanonicalSourceIndex` and the `localActualBaseSlice (n, j)` must
  equal the literal base section at `a0_j`. Until that identity is
  derived, every proposed countable reassembly remains falsifiable.

A second, sharper failure mode specific to the finite interface:

- **Setup.** Same `A = T = R`, `a0 = 0`. Take `piece 0 = (0,1) × [0,1]`
  and `piece 1 = (1,2) × [0,1]`. Both pieces are Borel, disjoint, and have
  empty `a0 = 0` section.
- **Failure.** The interface accepts any owner assignment. If
  `owner 0 = owner 1`, then the per-owner base budget `ownerCharge j`
  must be ≥ `∫⁻ t in [0,1], baseWeight t`. The theorem aggregates to
  `normalCharge * 2 * ownerCharge j`. With `normalCharge = 0` (because
  `normalWindow = (0,2)` does not contain `a0 = 0`), the literal
  `sliceCharge`-based bound is degenerate and the inequality cannot be
  re-expressed as a `G_q`-budget bound. The retreat to a literal
  `sliceCharge` requires the normal window to contain the literal `a0`
  of every owner — i.e. atom C1 above.
- **Verification.** Same `empty_baseSection_forces_empty_of_sectionControlled`
  check on the literal `a0`-section of each piece confirms the
  degenerate normal-budget issue.

## 不要混淆

- **Not R7.** R7 is the equation-(49) / equation-(50) tail integral and
  matrix branch algebra; it is `priority_unverified` and lives on its own
  track. The G2-2 cross-cell redistribution bridge does **not** reuse the
  R7 tail comparison, the registered fixed-matrix normalizer, or the
  branch-sign weight.
- **Not R4.** R4 is the branch-adapted two-contact Gaussian integrability
  + envelope atom. The cross-cell redistribution bridge does not assume
  any two-contact selector, no branch label, and no fixed-scale
  integrability. The two profiles (`nearContact`, `nearContactMajorant`)
  are unrelated to the owner / normal-window / base-portion triple in
  atom C1.
- **Not G1-2.** G1-2 closes the physical tube reassembly / ENNReal count
  summability bridge; the G2-2 cross-cell bridge is downstream of that and
  additionally requires the section-control witness (atom C1) and the
  per-owner `G_q` inequality (atom C2). G1-2 alone does not imply any of
  the three atoms above.
- **Not G2-1.** G2-1 is the countable actual-zero-slice area assembly;
  it derives the area integral of the local actual-slice image, but does
  not derive the cross-cell owner label, the per-owner `G_q` inequality,
  or the section-control witness. Atom C2 above is downstream of G2-1
  only in the sense that the local base slice is taken from G2-1; the
  per-cell `G_q` inequality must still be derived.

## 引用

All files are absolute paths under
`/home/hugo/codes/noise-selected-rectification-lean/`:

- `Research/NoiseSelectedRectification/P2CrossCellPhysicalBaseRedistributionSufficient.lean`
- `Research/NoiseSelectedRectification/P2ActualPhysicalChargePrelude.lean`
- `Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean`
- `Research/NoiseSelectedRectification/P2NSRSOwnerMultiplicity.lean`
- `Research/NoiseSelectedRectification/P2NSRSActualZeroSlicePhysicalBaseArea.lean`
- `Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean`
- `Research/NoiseSelectedRectification/P2NSRSCountablePhysicalBaseAreaAggregation.lean`
- `Research/NoiseSelectedRectification/P2G1_2ENNRealPhysicalTubeReassembly.lean`
- `Research/NoiseSelectedRectification/P2PeriodicIsolatedCountableCrossCellRedistribution.lean`
- `Research/NoiseSelectedRectification/P2ProductSectionDomination.lean`
- `Research/NoiseSelectedRectification/P2G1_2PhysicalTubeReassemblySufficient.lean`
- `Research/NoiseSelectedRectification/todo/G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`
- `Research/NoiseSelectedRectification/todo/G2_2_RESTRICTED_SINGLE_CHART_COMPACT_CORE_AUDIT_20260915.md`
- `Research/NoiseSelectedRectification/todo/G2_2_OWNER_MAP_INTERFACE_BLUEPRINT_20260913.md`
- `Research/NoiseSelectedRectification/todo/G2_2_OWNER_MULTIPLICITY_BLUEPRINT_20260913.md`
- `Research/NoiseSelectedRectification/todo/G2_2_OWNER_MULTIPLICITY_EVIDENCE_20260913.md`
- `Research/NoiseSelectedRectification/todo/G2_2_CANONICAL_SLICE_CHARGE_BLUEPRINT_20260913.md`
- `Research/NoiseSelectedRectification/todo/G2_2_CANONICAL_SLICE_CHARGE_EVIDENCE_20260913.md`
- `Research/NoiseSelectedRectification/todo/G2_2_PRODUCT_SECTION_DOMINATION_EVIDENCE_20260914.md`
- `Research/NoiseSelectedRectification/todo/G2_2_GLOBAL_TAIL_OBLIGATION_AUDIT_20260912.md`
- `Research/NoiseSelectedRectification/todo/G2_2_ABSTRACT_TAIL_TRANSFER_AUDIT_20260912.md`
- `Research/NoiseSelectedRectification/todo/G2_N2_GEOMETRIC_BLOCKER_REPLAY_AUDIT_20260913.md`
- `Research/NoiseSelectedRectification/todo/N2_INDEXED_BUDGET_INTERFACE_AUDIT_20260913.md`
- `Research/NoiseSelectedRectification/todo/05_execution_ledger.md`
- `Research/NoiseSelectedRectification/P2_PHASE_II_ROADMAP.md`
- `Research/NoiseSelectedRectification/P2_INDEPENDENT_CLAIM.md`
- `Research/NoiseSelectedRectification/P2_G0_EXACT_CLASS.md`
- `Research/NoiseSelectedRectification/MEMORY.md`
- `Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md`
- `Research/NoiseSelectedRectification/P2_G2_PROOF_MAP.md`
- `Research/NoiseSelectedRectification/P2_G2_GENERIC_BRIDGE_BLOCKER.md`
- `scripts/NSRTrustedBoundary.lean`
- `scripts/check_nsr_trusted_boundary.sh`

---

**Disclaimer.** This file is a blueprint-only note. No `.lean` source has
been added, no `import` has been added to `scripts/NSRTrustedBoundary.lean`,
no entry has been added to `Research/NoiseSelectedRectification/todo/05_execution_ledger.md`,
and no claim is made that G2-2 is closed, that NSR-S is proved, or that
the cross-cell physical-base redistribution extends to a general countable
summation. G2-2 remains `in_progress` on its current open obligations.
