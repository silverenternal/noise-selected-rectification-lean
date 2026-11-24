# G1-2 finite directional area bound evidence (2026-09-19)

`G1_2FiniteDirectionalAreaBound20260919.lean` is a kernel-checked measure-level corollary. Under the explicit countable ENNReal area assembly, every finite subfamily and every `Finset.range N` truncation is bounded by the assembled area; finite assembled area implies finite truncations, and range truncations are monotone. It does not prove NSR-S ownership or source-to-base image realization; G1-2/G2-1 remain `in_progress`.

Verification: `lake env lean Research/NoiseSelectedRectification/G1_2FiniteDirectionalAreaBound20260919.lean` (no `sorryAx`; standard kernel axioms only).
