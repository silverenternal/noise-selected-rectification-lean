# Conditional certified-cell / canonical-source identification (2026-09-25)

`N2CertifiedCanonicalSourceImageIdentification20260925.lean` proves the exact
same-allocation transport available from the current APIs.  If a caller
supplies the literal equality

`A.anchored.ambientCell i = canonicalSourceOfIndex data hclean howner j`,

then the existing `slice_image_eq` gives

`actualZeroSlice ... '' A.anchored.tangentCell i =
 canonicalSourceOfIndex ... j ∩ data.zeroFibre`.

A second theorem transports Borel measurability from the canonical source and
zero fibre to that exact slice image.  Both declarations kernel-check with only
standard axioms and the module is included in `lakefile.lean`.

No equality is asserted without the displayed `hcell` premise: the current
construction produces certified allocation cells by disjointifying source
windows, while canonical sources are separately indexed open COV cells.  The
construction APIs do not currently provide this literal cell identification.
