# ENNReal rpow factor limit

Compose continuous `Real.toNNReal` with affine `1+δ`, the ENNReal coercion,
and `ENNReal.continuous_rpow_const`; apply the resulting Tendsto chain at
zero. This closes the rpow factor only; inverse affine factors use the
separate finite-point `tendsto_inv_iff` atom.
