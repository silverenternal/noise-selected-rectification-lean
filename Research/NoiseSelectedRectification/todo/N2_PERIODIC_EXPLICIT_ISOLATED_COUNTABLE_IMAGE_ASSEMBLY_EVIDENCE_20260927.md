# Periodic original isolated-owner image assembly (2026-09-27)

**State: passed conditionally on the original canonical nonescape premise.**

`N2PeriodicExplicitIsolatedCountableImageAssembly20260927.lean` keeps the
literal original disjointified owner index `n` and intersects each allocated
cell with the original isolated-label subunion.  It proves:

- each owner pair-cell and its explicit upper-strip COV image are measurable;
- the owner pair-cells are pairwise disjoint and their union is exactly the
  original selected isolated-label set;
- injectivity of the explicit COV chart transfers disjointness to the countable
  image family;
- the image integrals reassemble exactly as one countable `tsum`, with no
  replacement source enumeration or multiplicity factor;
- the resulting image `tsum` inherits the genuine original selected isolated
  likelihood bound of order `epsilon^2`.

The theorem retains `HasCanonicalNearLevelNonescape` and the nonempty zero-fibre
hypothesis.  It is an image-assembly and tail-charge middleware result; it
does not prove canonical nonescape, identify sheet-labelled images, or close
the generic nonlinear physical `G_q` majorant.

Verification: focused `lake env lean` compilation passes; the two reported
assembly declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

