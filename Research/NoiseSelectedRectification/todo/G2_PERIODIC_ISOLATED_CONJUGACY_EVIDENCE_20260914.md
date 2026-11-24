# G2 periodic isolated conjugacy evidence

Status: **completed explicit root-to-root residual conjugacy atom**.

`P2NSRSPeriodicIsolatedConjugacy.lean` defines the output reflection

```text
S_n(a,b) = ((-1)^n * a, b)
```

and proves both `S_n(S_n(z)) = z` and

```text
periodicMixedForward(T_n(u,v)) = S_n(periodicMixedForward(T_0(u,v))).
```

Here `T_n` is the existing literal isolated translation coordinate.  The
proof is an exact rearrangement of the checked periodic normal form, so it
adds no inverse-function or atlas hypothesis.

This supplies the sign/reflection part of the proposed F-local coordinate
transport. It does not identify the P1 translation coordinate with the
rank-selected F coordinate: the latter additionally derivative-normalises the
normal component, where the explicit `pi` scale remains to be inserted. Nor
does it prove naturality of `HasStrictFDerivAt.localInverse`.

Verification is in `G2_PERIODIC_ISOLATED_CONJUGACY_CHECK_20260914.log`; both
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
