# G3 finite-noise observable-family limit blueprint

## Goal

Provide a kernel-checkable conditional composition theorem for a normalized
finite-noise posterior family.  If every unit bounded-Lipschitz observable of
the literal family eventually agrees with a witness family, and the witness
family has a bounded-Lipschitz limit, then the literal family converges after
packaging its explicitly supplied probability certificates.

## Scope and assumptions

The theorem is purely an interface composition.  It assumes probability at
each noise value, observable reassembly for every unit-BL test, and the witness
BL convergence.  It does not prove normalization, cell allocation, energy
bounds, or a zero-noise posterior limit.

## Verification

`P3FiniteNoiseObservableLimit.lean` is checked with `lake env lean` and its
trusted axioms are printed.  The expected boundary is the standard Mathlib
boundary (`propext`, `Classical.choice`, `Quot.sound`) with no `sorryAx`.
