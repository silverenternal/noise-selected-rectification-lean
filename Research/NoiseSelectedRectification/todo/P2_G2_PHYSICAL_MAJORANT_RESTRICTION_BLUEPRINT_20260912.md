# G2 physical-majorant restriction atom blueprint

Given the conditional noise-dependent `Spec` interface, prove that its cellwise bound is inherited
by an arbitrary subset `E ⊆ cell i` in the common small-noise window.  The proof uses monotonicity of restricted
measures and `lintegral_mono'`; it does not assume a nonlinear area/coarea
formula or instantiate an NSR-S geometry.

Target: `lintegral_g_restrict_le_profileScale_mul_ownerMass` in
`P2NSRSPhysicalMajorant.lean`.

## Finite mass under countable restriction

For every index `i`, let `E i ⊆ cell i`. Monotonicity of restricted measures
bounds the majorant integral on `E i` by its integral on `cell i`.
`ENNReal.tsum_le_tsum` bounds the total restricted mass by the original total;
`ne_top_of_le_ne_top` then proves finiteness. No measurability of `E i` is
needed for this monotonicity argument. There remains only one subset per
index; duplicating the same owner's budget for infinitely many children is
not licensed by this result.

For an integrand dominated a.e. by the same majorant, first apply
`lintegral_mono_ae`, then the same sum comparison. Convert the resulting
finite ENNReal total to a genuinely summable real series using
`ENNReal.summable_toReal`. This supplies the real-valued domination interface
used by Tannery arguments without an external summability postulate.

The earlier API obstacle was a type/semantic mistake, not a missing Mathlib
result: `Summable` is automatic for ENNReal and finite total is the required
condition. This extension does not prove the geometric origin of the bound.


## Minimal overcounting counterexample

`repeated_owner_unit_budget_is_infinite` formally proves that assigning unit
budget to every child indexed by `ℕ` has ENNReal total `∞`, even when the owner
unit mass is finite. This is a blocker witness, not an NSR-S instance.


`product_budget_tsum_le_owner_tsum` formalizes legal owner分摊 on `α × J`: a per-owner child-budget tsum bound implies the global owner-budget bound.
