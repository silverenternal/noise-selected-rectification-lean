# G2 rank-selected local-inverse affine-conjugacy blueprint

The periodic source motion is affine, while the proved generic theorem uses a
linear transport after each local coordinate map has absorbed its basepoint.
The remaining specialization has three independently checkable steps.

1. Build a continuous-linear equivalence from the root-zero derivative-range
   subtype to the root-`n` derivative-range subtype using the output sign,
   and from the two selected kernel subtypes using the source translation's
   linear part.
2. Combine these maps, including the `WithLp 2` product transport, into the
   target equivalence `Q` required by
   `rankSelectedLocalInverse_congr_of_affineConjugacy`.
3. Prove the rank-selected Euclidean coordinate germ equality after the
   basepoint translations. Applying the generic theorem then gives inverse
   germ transport and permits transport of a root-zero target ball.

No step may identify root-dependent subtype products definitionally. The
output sign and derivative range must be transported explicitly.
