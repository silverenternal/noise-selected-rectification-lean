# R4 literal three-region decomposition evidence

`P2TwoContactThreeRegionDecomposition.lean` names the actual fixed-standard-
Gaussian density for the two-contact residual and proves it is integrable on
the whole real line.  The proof uses the pointwise bound
`0 <= twoContactLikelihood epsilon x <= 1`, so the density is dominated by
the normalized Gaussian PDF.

The two literal cutoff sets are `[-1/3,1/3]` and `[2/3,4/3]`.  They are
measurable and disjoint; their union together with its literal complement is
the whole line.  Consequently

```text
totalEvidence epsilon = quadraticCutoffEvidence epsilon
  + quarticCutoffEvidence epsilon + exteriorEvidence epsilon.
```

This is an exact set-integral identity for the same weighted density used by
the existing local and exterior ratio modules.  It does not by itself prove a
ratio limit or posterior selection; those remain the separate analytic inputs
to `P2ThreeRegionSelection`.

