# Blueprint: local inverse-chart Gaussian COV integrability

`P2NSRSEuclideanLocalGaussianCOV.lean` supplies a separately checkable local
change-of-variables package: compact inverse-chart images are measurable and
the Gaussian likelihood/COV integrands (also after multiplication by a
continuous test weight) are integrable; the weighted image integral equals the
corresponding Gaussian COV integral.  This is a candidate supporting atom for
G2-2's finite-cell estimates.

The statements are local to one compact chart and do not provide a uniform
physical-cell majorant, countable assembly, or the global `G_q` tail bound.
