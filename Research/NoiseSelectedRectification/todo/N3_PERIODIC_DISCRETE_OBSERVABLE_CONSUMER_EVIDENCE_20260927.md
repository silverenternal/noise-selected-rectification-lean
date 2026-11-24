# N3 periodic discrete observable consumer interface audit (2026-09-27)

The abstract estimate

```text
|tsum (p_i * f_i) + c*f_c - tsum (a_i*f_i)|
  ≤ tsum |p_i-a_i| + c
```

was checked in a temporary no-sorry Lean derivation for summable `p`, `a`,
and pointwise defect.  It is not registered as a project theorem because the
literal completion bridge does not export an eventual `Summable` witness for
the epsilon-dependent original posterior root-label weights in the required
caller shape.  Without that witness the abstract estimate cannot be safely
instantiated as an original-posterior observable theorem.

This is an interface obstruction only.  It makes no ambient physical-TV claim
and does not alter the already proved discrete completion bridge.
