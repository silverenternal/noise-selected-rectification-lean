# N1 raw-tube cemetery: same-image physical COV

`N1N2RawTubeCemeteryPhysicalCOV20260926.lean` bridges the **actual** N1 raw-tube cemetery to the existing Euclidean inverse COV source. `cemeteryInverseSource` applies the finite-noise `normalAffine` map and `WithLp.toLp 2` to precisely `rawTubeCemetery`; `cemeteryInverseSource_physicalImage` proves that its local-inverse image is exactly the cemetery's existing `rawNormalPhysicalPoint` image. The image remains in the one promoted N2 complement.

`measurableSet_rawTubeDomain` proves the active raw domain Borel directly from `A.anchored.tangent_measurable` and continuity of `normalAffine`. The promoted complement is Borel; `measurableSet_rawTubeCemetery_of_continuousOn` proves the raw cemetery Borel whenever the actual physical inverse map is continuous on that raw domain. For positive noise, normal rescaling is injective; `measurableSet_cemeteryInverseSource_of_continuousOn` applies Lusin–Souslin to prove its precise inverse-coordinate image Borel. Thus callers no longer supply the source measurability hypothesis `hC`.

Under the explicit raw-domain continuity hypothesis and hypotheses that this source is contained in its centre's IFT target and agrees there with the `C¹` IFT inverse, `cemetery_physical_measurable_and_gaussianCOV` proves both measurability of the physical image and an exact Gaussian-prior COV identity. The right side retains the full derivative determinant of the actual inverse composed with the derivative equivalence; it uses the same source and image, with no frozen Jacobian or substitute cell. `cemetery_gaussianCOV_le_gap_mass` combines that identity with the existing promoted-complement residual-energy barrier to bound the COV integral by `exp (-(level² / (2 ε²)))` times the physical prior mass of the cemetery image.

This is a conditional **ambient-volume** COV. The present `CertifiedRadiusAnchoredSliceAllocation` supplies a tangent radius and area certificate, but does not by itself certify that the whole raw domain lies in a region where the actual inverse is continuous, nor that the whole cemetery source lies inside one IFT target with `C¹` agreement. Raw-domain continuity replaces the former `hC` premise; it is a genuine geometric obligation, not an assertion derived from the radius alone. The new result also does not identify the normal Lebesgue × tangent Hausdorff raw integral with its ambient-volume integral; the determinant and normal-rescaling factors needed for that comparison remain a separate obligation. Countable images can overlap, so no one-time sum over all chart indices is inferred.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryPhysicalCOV20260926.lean
```

The command exited 0. Each printed theorem uses only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. No TODO registry, main path, lakefile, or trusted file was changed.
