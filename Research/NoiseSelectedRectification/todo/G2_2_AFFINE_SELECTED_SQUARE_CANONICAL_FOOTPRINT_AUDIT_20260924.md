# G2-2 affine selected-square canonical-footprint audit (2026-09-24)

The new cell is the literal ambient pullback of the same global-coordinate square used in the local selected/canonical source-incidence theorem. Its derivative-coordinate object is exactly `canonicalOwnedCoordinateSubcell ... q cell`, not the raw `ℝ × ℝ` square.

The theorem proves the exact set relation

```lean
e ⁻¹' (chart '' cell) = (fun w => WithLp.ofLp (e w)) ⁻¹' canonicalOwnedCoordinateSubcell ... cell
```

and Borelness of both physical cell and footprint. It thereby closes the earlier *set/source* part of the raw-to-footprint gap for one local square.

It does not establish the distinct measure/density edge: no theorem supplies the required product-measure/Radon--Nikodym equality for this raw/frozen density, a normal cylinder, a least-index allocated child, or the literal `sliceCharge` bound. The downstream normal-tube consumer remains uninstantiable at `hcoordinate_product`, `hcylinder`, and `hbase_charge`. No tail/coarea/NSR-S/posterior claim follows.
