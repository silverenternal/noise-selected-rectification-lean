# G1-2 directional area monotone exhaustion (2026-09-19)

Status: **verified conditional atom**; parent G1-2 remains `in_progress`.

The Lean module `G1_2DirectionalAreaMonotoneLimit20260919.lean` proves three
measure-level interfaces for any sequence `contribution : ℕ → ℝ≥0∞` with an
explicit countable assembly `assembledArea = ∑' i, contribution i`:

* finite range sums tend to the assembled area (`ENNReal.tendsto_nat_tsum`);
* the supremum of all range truncations equals the assembled area;
* an independent upper bound on every range truncation bounds the full tsum.

The module builds successfully with `lake build
Research.NoiseSelectedRectification.G1_2DirectionalAreaMonotoneLimit20260919`.
The result does not prove the NSR-S geometric hypotheses (measurability,
ownership, image realization, or disjointness); those remain upstream
obligations of the countable directional-area assembly.
