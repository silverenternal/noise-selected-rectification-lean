# G2-2 affine global frozen/raw rectangle composition evidence

`G2_2AffineGlobalFrozenRawRectangleCOV20260924.lean` proves pointwise global
frozen-seed/raw-coupled equality, equality of their product-rectangle masses,
and equality of that frozen product mass with the ambient raw-pullback mass.
Focused verification passed with only `propext`, `Classical.choice`, and
`Quot.sound`. The result stays entirely raw/global.

Registered replay: `lake build` passed (9,817 jobs); trusted boundary checked
14,550 declarations and the boundary script passed. Coverage: 544 cited /
1,167 closure / 0 missing / 0 uncovered; snapshot SHA-256
`89aa265e435c702a1508ba3310f77003ccb7255950b38e4200035d1c13a71e64`.
