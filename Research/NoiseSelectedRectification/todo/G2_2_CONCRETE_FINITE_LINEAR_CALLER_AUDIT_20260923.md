# G2-2 concrete finite-linear caller audit (2026-09-23)

**Status:** partially advanced; still `blocked` before a full caller.  This is an
applicability audit of
`G2_2ConcreteFiniteLinearComposition20260923.gaussianPhysical_cell_le_normalConstant_mul_sliceCharge`,
not a claim that its conditional conclusion has been instantiated.

## Candidate search and first obstruction

Two literal models were checked.

| candidate | available artifact | admission result |
|---|---|---|
| affine sheet `F(s,v)=v` | `G2_2AffineSheetSkeleton20260923.lean` | **first premise resolved:** a Euclidean `NSRSFibreSkeleton 2 1 Unit`, exact zero fibre, local ownership, and clean-stratum compatibility are now proved. The remaining caller certificates below are still absent. |
| Euclidean nonperiodic sheet | `P2NSRSPositiveWitnessOwnership.nonperiodicNSRSSkeleton` | it supplies the skeleton and `nonperiodicNSRSSkeleton_hasLocalStratumOwnership`, but its forward map is transported from `nonperiodicSheetForward (s,v) = (1+s²)v`; it is not the requested globally affine realization.  No current declaration supplies its `HasCleanStratumCompatibility`, `HasCanonicalNearLevelNonescape`, a canonical owned cell, or the analytic/cylinder/charge package below. |

The prior first obstruction, the absent **Euclidean NSR-S skeleton
realization**, is resolved by `G2_2AffineSheetSkeleton20260923`. The current first unmet caller family is the uniform canonical-nonescape certificate; the Gaussian-prior and local owned-COV-cell packages are now resolved.  The source inspection was exact:

```text
P2AffineSheetGeometry.lean: affineSheetForward : ℝ × ℝ → ℝ
P2NSRSPositiveWitnessOwnership.lean: nonperiodicNSRSSkeleton : NSRSFibreSkeleton 2 1 Unit
```

A repository-wide declaration search for
`affine.*NSRSSkeleton`, `HasCleanStratumCompatibility.*nonperiodic`,
`IsCanonicalOwnedCOVCell.*nonperiodic`, and the required frozen-density/cylinder
symbols returned no caller certificate.

## Premise-by-premise reconciliation

| theorem premise family | reusable checked interface | concrete caller evidence | status |
|---|---|---|---|
| NSR-S data, clean compatibility, ownership, canonical nonescape, nonempty fibre | affine skeleton and `G2_2AffineSheetCanonicalNonescapeBridge20260923` | skeleton/clean/ownership/nonempty fibre are proved; nonescape follows conditionally from a uniform reciprocal-grid COV certificate, which remains open | partial |
| Gaussian-prior compatibility | `G2_2AffineSheetGaussianPrior20260923.lean` | the named standard Gaussian prior is both compatible and a probability measure for `affineSheetNSRSSkeleton` | resolved for affine sheet |
| canonical owned COV cell and Borel physical subcell | `G2_2AffineSheetCanonicalCOVCell20260923.lean` | for every affine stratum point, a named `IsCanonicalOwnedCOVCell`, Borel source subcell, source containment, and exact zero-fibre recognition are now proved | resolved locally |
| source/chart/window containment, inverse equality, `C¹`, integrability and Borel coordinate cell | coordinate subcell and product rectangle modules | local inverse/chart agreement, `C¹`, Borel compact coordinate pieces and a coordinate product rectangle are proved; the physical allocation/integrability package is absent | partial |
| actual determinant-times-Gaussian `rho` and measurability | `G2_2FrozenHaarGaussianDensityMatch20260923` derives the equality **after** these local coordinate hypotheses | no live candidate density identification | blocked |
| measurable normal cylinder | `IsCylindricalNormalDomain` is a caller premise | no positive-thickness canonical allocation cylinder | blocked |
| live Haar-density product envelope and normal integral | `G2_2FrozenHaarCoupledNormalTube20260923` consumes these | affine pointwise likelihood estimates concern the raw product model, not `frozenHaarPulledProductDensity` on a canonical NSR-S coordinate cell | blocked |
| same-child base integral bounded by `sliceCharge` | product-saturated/canonical slice APIs give conditional transport | no base-weight inequality for the selected canonical child | blocked |

The affine-sheet Gaussian-prior row is now discharged. No existing module can call the theorem without reintroducing its other
unproved hypotheses under new names.  Such a wrapper would provide no new
mathematical result, so none was added.

## Boundary tests and countermodels

1. `G2_2DisjointificationInteriorObstruction20260923.lean` proves that a
   least-index child can contain `1` while no ambient ball at `1` is contained
   in that child.  Parent-cover openness and pointwise coverage therefore do
   not supply the local allocated geometry from which a positive-thickness
   canonical cylinder or same-child charge estimate might be inferred.
   This is an obstruction to an inference rule, not a proof that every child
   fails to be cylindrical.
2. `G2_2ZeroFibreSubcellCylinder20260921.lean` supplies a cylinder only after
   restricting the cell to the literal zero fibre.  Its normal window is a
   singleton, so it cannot serve as a positive normal-tube mass caller.
3. The Haar factor cannot be removed: the finite-linear transport retains it
   explicitly.  Replacing a linear coordinate equivalence by a scalar dilation
   changes product-volume mass; the raw affine sheet envelope alone is not a
   substitute for the frozen-Haar density premise.

## Smallest next atom

The Gaussian-prior and local owned-COV-cell instances are complete. The affine nonescape bridge is also complete **conditional on** a uniform reciprocal-grid COV certificate; proving that certificate is the smallest remaining global geometric atom. The coordinate product rectangle does not provide a physical cylinder. A separate allocation construction is still required for a positive-thickness canonical cylinder, live Haar-density envelope, and same-child `sliceCharge` bound.

## Raw physical affine rectangle (separate completed calibration)

`G2_2AffinePhysicalRectangle20260923.lean` now constructs a one-child strict
physical allocation on the literal finite normal-by-tangent rectangle.  It
proves positive normal thickness, the raw coupled envelope, exact same-child
base mass, and a finite raw product-volume mass bound.  This resolves the
existence of a genuine physical cylinder/envelope/child-charge package in the
**raw affine model**.  It does not resolve the caller row: the new child has
no proved equality with a selected canonical NSR-S COV subcell and its base
mass is not a `sliceCharge`.  See
`G2_2_AFFINE_PHYSICAL_RECTANGLE_EVIDENCE_20260923.md`.

## Reconciliation after raw affine finite-measure registration (2026-09-23)

`G2_2AffinePhysicalRectanglePosteriorAtom20260923.lean` was checked against
all premises of
`gaussianPhysical_cell_le_normalConstant_mul_sliceCharge`.  It adds a finite
raw measure, not a missing canonical caller premise:

| caller field | affine family now supplies | why it still cannot fill the field |
|---|---|---|
| `cell : Set (NSRSAmbient 2)` and `hcell` | a raw rectangle `Set (ℝ × ℝ)` and its restricted weighted measure | no theorem identifies this raw coordinate rectangle with a Borel source subcell of an affine-sheet canonical owned COV cell |
| `hnonescape` | a bridge from a uniform reciprocal-grid certificate | the certificate remains a hypothesis; no unconditional `HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...` declaration was found |
| `hcylinder : IsCylindricalNormalDomain ... cell normalWindow` | a literal raw normal-by-tangent rectangle | the structure requires equality of the **canonical** coordinate subcell with `normalWindow × canonicalOwnedBaseFootprint`; the raw rectangle has no relation to either selected object |
| `rho`, `hrho`, `hproductMeasurable` | raw `affineCoupledDensity` is measurable enough for its raw finite-mass proof | the caller's density is determinant-times-Gaussian likelihood on the actual local inverse, then `frozenHaarPulledProductDensity`; no equality to `affineCoupledDensity` is proved |
| `henvelope`, `hnormal_bound` | raw square-completion envelope and a raw normal interval bound | their domain is the raw rectangle, whereas the caller quantifies over `normalWindow × canonicalOwnedBaseFootprint` and its frozen-Haar density |
| `hbase_charge` | exact raw zero-normal-section mass `ofReal (2*S)` | the right side demanded by the caller is `sliceCharge q ... n`; no inequality/equality transports raw same-child charge to that canonical charge |

The repository search was run against `IsCylindricalNormalDomain`,
`frozenHaarPulledProductDensity`, `affinePhysicalRectangleRawMeasure`,
`affineCoupledDensity`, affine `sliceCharge`, affine canonical nonescape, and
affine reciprocal-grid certificates.  The only affine hits for the raw density
and raw measure are the raw calibration modules; the only affine nonescape
result has `hgrid` as an explicit argument.  The only direct cylindrical
certificate found is `G2_2ZeroFibreSubcellCylinder20260921`, whose normal
window is the zero singleton and therefore cannot prove a positive-thickness
normal-tube caller.

Consequently, adding a concrete call now would merely repackage missing
premises as hypotheses and would not advance the theorem.  The concrete
finite-linear caller remains **blocked**, with the first global missing
certificate still the uniform reciprocal-grid owned-COV statement.  Even after
that geometric certificate, a separate actual source-to-cylinder identity,
frozen-Haar density match/envelope, and raw-to-canonical same-child-charge
transport are required.

## Re-audit against the affine floor facts (2026-09-23, certificate-chain pass)

The certificate chain was re-run after the affine local-floor and raw
physical-rectangle registrations.  The following concrete facts are now
simultaneously kernel checked:

| requested certificate family | affine artifact | exact verified content | caller status |
|---|---|---|---|
| zero-fibre allocation | `G1_2AffineSheetAnchoredAllocation20260923` | a `ZeroFibreAnchoredSliceAllocation` exists, with every physical base equal to its actual tangent-slice image | resolved only on the zero fibre |
| zero-fibre reassembly | `G1_2AffineSheetAnchoredSliceReassembly20260923` | the union of the pairwise-disjoint anchored physical bases is exactly the literal affine zero fibre | resolved only on the zero fibre |
| local live density floor | `G1_2AffineSheetFloorRefinedAllocation20260923` | each zero-fibre point has an ambient open neighbourhood and a strictly positive lower bound for the live intrinsic integrand | resolved locally |
| positive normal cylinder and coupled envelope | `G2_2AffinePhysicalRectangle20260923` | one raw `(normal,tangent)` rectangle has a nonempty open normal interval and a coupled-density product envelope | resolved in raw coordinates |
| same-child charge | `G2_2AffinePhysicalRectangleSliceCharge20260923` | the raw rectangle mass is bounded by its normal factor times the exact weighted zero-normal section of that *same* rectangle | resolved in raw coordinates |
| finite raw measure | `G2_2AffinePhysicalRectanglePosteriorAtom20260923` | the raw rectangle's weighted measure is finite | resolved in raw coordinates |

These facts do **not** instantiate the conditional composition theorem.  The
first failed hand-off is now precise.  The new open floor domain is indexed by
an anchored child only after an allocation has been built from the selected
family of domains.  `FloorRefinedAnchoredSliceAllocation` packages the desired
output, but it has no constructor from the pointwise affine floor domains.
The current common-normal-rank constructor existentially chooses
`commonWindow`; it offers no theorem that its choice is contained in the
preselected floor domain at the same centre.  Intersecting its old tangent
cells afterwards loses the exact global cover/reassembly identity.  Thus it
cannot prove the per-child live-floor premise of
`anchored_actualSliceArea_le_assigned_sliceCharge`.

Independently, the affine canonical-nonescape theorem still requires a single
uniform `IsReciprocalGridCanonicalOwnedCOVCell` index over the noncompact
sheet.  Horizontal translation invariance of the residual, derivative,
fibre, and metric balls is formalized, but the internally selected strict-IFT
chart source has no translation-naturality theorem.  Hence this geometric
atom cannot turn the zero-fibre allocation into an
`AnchoredCanonicalSliceBridge`.

Consequently there are two earliest noninterchangeable missing interfaces:

1. a **parameterized countable floor-window allocation constructor**, producing
   exact actual slice images and reassembly while retaining containment in the
   caller-selected floor domains; and
2. a **uniform canonical-grid certificate** (or a direct canonical-region
   theorem) for the affine sheet.

Neither raw rectangle solves either interface: its `StrictPhysicalTubeAllocation`
uses a one-element index and literal product coordinates, whereas canonical
`sliceCharge` is attached to a selected near-level child.  There is no proved
identity between their base sets, coordinate densities, or measures.  Calling
the conditional theorem by postulating those identities would merely rename
its missing hypotheses.

### Focused verification

The following focused replays completed after this audit update:

```text
lake env lean G1_2AffineSheetFloorRefinedAllocation20260923.lean
lake env lean G1_2AffineSheetAnchoredSliceReassembly20260923.lean
lake env lean G2_2AffinePhysicalRectanglePosteriorAtom20260923.lean
lake env lean G2_2AffineSheetCanonicalNonescapeBridge20260923.lean
```

Every printed declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`.  No caller, canonical charge theorem, global posterior, tail, or
BL conclusion is asserted by this re-audit.
