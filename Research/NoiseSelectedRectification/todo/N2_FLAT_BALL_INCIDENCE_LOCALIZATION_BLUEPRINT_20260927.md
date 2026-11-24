# Flat ball-source subclass: derived matching-scale localization

The conditional actual-cell tail consumer in
`N2CanonicalIncidenceOccupancyTail20260927` still assumes uniform
matching-scale localization. This atom removes that premise for a concrete
flat geometric subclass of the canonical least-index construction.

Take an arbitrary countable family of positive-radius physical balls in
`ℝ×ℝ`, each centered at `(0,c_n)` on the zero fibre of `F(a,t)=a`:

```
U_n = Metric.ball (0,c_n) r_n,
S_n = disjointifyCover U n,
Z = {p | p.1=0},
T_n = (S_n∩Z) ∪ ⋃_{k<n}(S_k∩Z).
```

The radii and centers are arbitrary; no local coefficient or summability is
assumed. `S_n` is the exact least-index physical allocation of these source
balls. The intended theorem is, for every `n`, `t>0`, and
`p∈S_n` with `|p.1|≤t`,

```
p ∈ Metric.thickening (2*t) T_n.
```

Proof atoms: the vertical projection `P(a,t)=(0,t)` is nonexpansive relative
to every zero-centered product ball, so `P(p)∈U_n`; least-index ownership
places `P(p)` in `S_n` or a strictly earlier allocated cell; `P(p)∈Z`;
and `dist(p,P(p))=|p.1|≤t<2t`. The frontier term of the generic incidence
set is unnecessary in this subclass.

The companion consumer uses the single physical incidence union
`I_N(t)=⋃_{n≥N}(S_n∩thickening(2*t,T_n))`. It retains only the one-time
charge `μ.real(I_N(t))≤C_N t` with `C_N→0`. The matching-scale localization
premise is absent because the preceding F-side theorem supplies it for all
indices and scales. The existing Gaussian shell theorem then yields a
uniform `epsilon^(-1)` selected-tail likelihood bound. This companion is
still conditional on the one-time charge; it does not infer that charge
from an intrinsic `G_q` budget.

This is a nontrivial F-side producer of the localization premise for a flat
ball-source allocation. The theorem does not say the current opaque affine
canonical enumeration is definitionally this exact product-ball family;
transport from its Euclidean source balls to this model must be checked
separately. It also does not prove the one-time incidence mass charge or the
generic nonlinear selected-tail theorem. A source family that is not stable
under `P` fails the proof at its first geometric step, as the earlier
rectangle countermodel indicates.

`N2FlatBallIncidenceLocalization20260927.lean` proves the projection
source-ball stability, exact same-or-earlier zero owner, uniform factor-two
matching-scale localization, and the conditional rank-one Gaussian selected
tail with the localization premise removed. Focused check:

```
lake env lean Research/NoiseSelectedRectification/N2FlatBallIncidenceLocalization20260927.lean
```

It passed. The four printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`; none has `sorryAx`. Flat ball-source
matching-scale localization: passed. One-time incidence charge and transport
to the opaque canonical affine enumeration: open.
