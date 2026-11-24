# N1 same-allocation off-fibre charge: blueprint (2026-09-27)

## Target

Let `C_n` be the literal disjoint promoted selected cells of one NSR-S
allocation and let `L_ε(z)` be the actual residual Gaussian likelihood. Find
one summable sequence `K_n` such that, for the common normal rank `q`,

```
∫_{C_n} L_ε dμ ≤ K_n ε^q        (every n and every ε>0).
```

Then countable exact reassembly gives, for every `N` and `ε>0`,

```
ε^{-q} ∫_{⋃_{n≥N} C_n} L_ε dμ ≤ ∑_{n≥N} K_n → 0.
```

This proves a uniform tail on the same physical allocation. Its conclusion
is stronger in scale than an eventual-in-`ε` tail and needs no second
replacement atlas. The theorem is formalized in
`N1SummableOffFibrePhysicalCharge20260927.lean`.

One sufficient *coefficient producer* is also formalized there. If all cells
admit a common tangent measure space, disjoint measurable tangent bases
`B_n`, a single integrable density `G`, and one distortion constant `D`,
and if the whole-cell physical inverse-COV estimate has coefficient
`D∫_{B_n}G`, exact disjoint integral reassembly makes that coefficient
summable. The resulting selected-tail theorem is
`exists_uniform_actualSelected_tail_of_common_tangent_envelope`.

## Proposed F-side producer

`N2SelectedCellOffFibreWeightedMajorant20260926.lean` already proves a
whole-cell physical inverse-COV estimate from two explicit certificates:
the *entire off-fibre curved image* lies over a fixed tangent base `B_n`, and
the live density is pointwise bounded there by
`D_n · exp(-|normal-centre|²/(2ε²)) · G_n(t)` uniformly in `ε`.
Its per-cell coefficient is the true linear Haar factor times `D_n`, the
normal Gaussian integral, and `∫_{B_n} G_n`. A future F-side theorem must
derive these certificates and prove the resulting coefficient sequence is
summable, preferably by comparison with the owner `G_q` budget. The
zero-normal selected-section area identity alone does not supply either
off-fibre certificate.

The common-frame/disjoint-base producer is deliberately **conditional**.
Canonical physical cell disjointness does not imply disjoint tangent
projections; `N2AffineSelectedOffFibreProjectionObstruction20260926.lean`
already warns about this exact issue. No existing generic F-side theorem
supplies the shared tangent frame, disjoint projected bases, or the live
off-fibre density estimate. These remain the producer obligations, and no
generic nonlinear class is claimed instantiated here.

## Current boundary

The new Lean theorem consumes the displayed local physical charge and
summability. It proves no such F-side producer and therefore does **not**
close `N1_GENERIC_PHYSICAL_COAREA`. The smooth Gaussian escape example in the
companion necessary-condition blueprint proves that zero-section `G_q`
finiteness plus bounded `DF` is insufficient without nonescape or a
comparable off-fibre condition; it is not a counterexample to full NSR-S.
