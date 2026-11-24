# G2-3 posterior reassembly composition blueprint

Goal: compose an already verified witness BL law with a literal posterior
whose every unit bounded-Lipschitz observable agrees with the witness
eventually as epsilon tends to zero. The equality is observable-wise and
eventual; it does not identify a selected tube with the full posterior.

Proof route: apply `BoundedLipschitzConverges` for the witness and transport
the integral limit through `Filter.Tendsto.congr'` using the reassembly
equalities. This isolates the final law composition from geometric proof
obligations.
