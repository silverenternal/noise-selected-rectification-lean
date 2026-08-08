# P2 complete posterior proof: periodic simple-root profiles

## Theorem

Let a profile satisfy "PeriodicSimpleRootProfile". Thus \(g\in C^3(\mathbb R)\) is
\(P\)-periodic for some \(P>0\), has a finite nonempty catalogue
\(R\subset[0,P)\) of all roots modulo \(P\), and each root has a uniform
nonzero derivative bound. Put

\[
F_g(x,y)=(y g(x),y(y-1)),\qquad E_g=|F_g|^2,
\]

and define the **actual** finite-noise posterior

\[
\mu_\varepsilon(dx\,dy)=Z_\varepsilon^{-1}
\exp[-(x^2+y^2)/2]
\exp[-E_g(x,y)/(2\varepsilon^2)]\,dx\,dy,\qquad\varepsilon>0.
\]

Then, as \(\varepsilon\downarrow0\), \(\mu_\varepsilon\) converges in
bounded-Lipschitz topology to the probability law supported on the sheet
\(y=0\) whose first marginal has density

\[
q_g(s)=
\frac{e^{-s^2/2}/\sqrt{1+g(s)^2}}
{\int_{\mathbb R}e^{-r^2/2}/\sqrt{1+g(r)^2}\,dr}.
\]

Moreover, the full union of the isolated rank-two root cells has normalized
mass \(O(\varepsilon)\). The constants may depend on the profile but not on
\(\varepsilon\).

This is a theorem for the declared profile class, not for the sine witness
alone. The Lean artefacts cited below formally check the exact residual,
rescaling, density, normalisation, and finitary allocation identities; the
compactness, one-dimensional MVT, Gaussian integration, and DCT steps below
are written explicitly as the human analytic proof needed for a manuscript.

## 1. Geometry supplied by P1

P1_PERIODIC_PROFILE_GEOMETRY_PROOF.md derives from the profile fields
numbers \(d,\rho,c,\eta,\delta,e_\delta>0\), with
\(\delta<\min(d/3,\rho,1/4)\). If

\[
Z=\{r+nP:r\in R,\ n\in\mathbb Z\},
\]

then distinct elements of \(Z\) are \(d\)-separated and

\[
|g(z+u)|\ge c|u| \quad(z\in Z,\ |u|\le\delta).
\]

Use the literal, pairwise disjoint cells

\[
I_z=(z-\delta,z+\delta)\times(1-\delta,1+\delta)
\]

and the narrow strip \(S_\delta=\mathbb R\times[-\delta,\delta]\). On the
physical complement of \(S_\delta\cup\bigcup_zI_z\),

\[
E_g\ge e_\delta>0. \tag{1}
\]

Within \(I_z\), write \((x,y)=(z+u,1+v)\). The exact energy identity and
the P1 coercivity bound give

\[
E_g(z+u,1+v)\ge
\alpha(u^2+v^2),\qquad
\alpha=(1-\delta)^2\min(c^2,1)>0. \tag{2}
\]

These are physical subsets of \(\mathbb R^2\); no chart label or cemetery
ownership convention is used in their definition.

## 2. Sheet limit at the correct scale

Use the larger selected sheet tube \(T=\{|y|\le1/2\}\), set
\(x=s,\ y=\varepsilon u\), and retain the Jacobian \(dy=\varepsilon\,du\).
P2PeriodicProfileSheetLaw.lean proves the exact identity

\[
E_g(s,\varepsilon u)=\varepsilon^2u^2
\{g(s)^2+(\varepsilon u-1)^2\}. \tag{3}
\]

Consequently the rescaled kernel is

\[
K_\varepsilon(s,u)=\mathbf1_{\{|\varepsilon u|\le1/2\}}
e^{-[s^2+\varepsilon^2u^2]/2}
e^{-u^2[g(s)^2+(\varepsilon u-1)^2]/2}.
\]

It tends pointwise to

\[
K_0(s,u)=e^{-s^2/2}e^{-u^2[1+g(s)^2]/2}.
\]

On the window, \((\varepsilon u-1)^2\ge1/4\), so

\[
0\le K_\varepsilon(s,u)\le e^{-s^2/2}e^{-u^2/8}. \tag{4}
\]

The right side is integrable. DCT and the literal COV therefore yield, for
every bounded continuous \(\varphi\),

\[
\varepsilon^{-1}\int_T\varphi(x,y)\,p_\varepsilon(x,y)\,dx\,dy
\longrightarrow
\int_{\mathbb R^2}\varphi(s,0)K_0(s,u)\,ds\,du. \tag{5}
\]

Here \(p_\varepsilon\) is the unnormalised density. Crucially,
\(\varphi(s,\varepsilon u)\) is kept inside DCT; this is not an invalid use
of a fixed-map continuous-mapping theorem. Integrating \(u\) gives

\[
A_g:=\int K_0=\sqrt{2\pi}\int_{\mathbb R}
\frac{e^{-s^2/2}}{\sqrt{1+g(s)^2}}\,ds\in(0,\infty). \tag{6}
\]

## 3. All non-sheet mass is lower order

For each \(I_z\), (2) and the prior give

\[
\int_{I_z}p_\varepsilon
\le C e^{-z^2/4}
\int_{\mathbb R^2}e^{-\alpha(u^2+v^2)/(2\varepsilon^2)}\,du\,dv
=\frac{2\pi C}{\alpha}e^{-z^2/4}\varepsilon^2. \tag{7}
\]

Here \(C=e^{\delta^2/2}\) is valid because
\((z+u)^2\ge z^2/2-u^2\) for \(|u|<\delta\). This is why the proof uses the
root-centred weight \(e^{-z^2/4}\), rather than the invalid stronger
\(e^{-z^2/2}\). P1's periodic Gaussian-tail lemma gives
\(\sum_{z\in Z}e^{-z^2/4}<\infty\), hence

\[
\sum_{z\in Z}\int_{I_z}p_\varepsilon=O(\varepsilon^2). \tag{8}
\]

On the remaining physical complement of \(T\), relation (1) and
\(\int e^{-(x^2+y^2)/2}\,dx\,dy=2\pi\) imply

\[
\int_{T^c\setminus\bigcup_zI_z}p_\varepsilon
\le 2\pi e^{-e_\delta/(2\varepsilon^2)}=o(\varepsilon). \tag{9}
\]

Indeed \(T^c\) is disjoint from the narrow strip \(S_\delta\), so every
point in this term lies in the P1 physical complement. Combining (8)--(9)
gives, also after multiplication by any bounded \(\varphi\),

\[
\int_{T^c}\varphi\,p_\varepsilon=o(\varepsilon). \tag{10}
\]

## 4. Normalization and bounded-Lipschitz convergence

Taking \(\varphi\equiv1\) in (5), adding (10), and using (6) yields

\[
\varepsilon^{-1}Z_\varepsilon\longrightarrow A_g>0. \tag{11}
\]

For a bounded continuous \(\varphi\), divide the sum of (5) and (10) by
(11). The quotient is precisely \(\int\varphi\,d\mu_\varepsilon\) and its
limit is

\[
A_g^{-1}\int_{\mathbb R}\varphi(s,0)e^{-s^2/2}
\left[\int_{\mathbb R}e^{-u^2[1+g(s)^2]/2}\,du\right]ds.
\]

This is \(\int\varphi(s,0)q_g(s)\,ds\). Every bounded-Lipschitz test is
bounded continuous, so this is exactly bounded-Lipschitz convergence.
Finally, (8) divided by the positive linear lower bound following from
(11) proves the stated normalized \(O(\varepsilon)\) isolated mass.

## Formal support and scope

- P1PeriodicCleanFibreClass.lean proves the true fibre/energy algebra.
- P1PeriodicCleanFibrePhysicalCells.lean proves literal cell/strip
  disjointness.
- P1PeriodicProfileGeometry.lean proves periodic root-label noncollision
  and translate escape.
- P2PeriodicProfileSheetLaw.lean proves actual-density integrability and
  positivity, exact physical COV, the rescaled DCT, observable DCT, and the
  actual posterior probability-measure construction.
- P2PeriodicPosteriorNormalization.lean proves the scalar common-scale
  quotient and codimension-gap normalization algebra.

The Lean modules contain no sorry, locally declared axioms, or opaque proof
shortcuts. Their role is to verify the concrete algebra and measure objects;
the displayed proof is the complete analytic argument, not a claim that Lean
has formalized every compactness or Gaussian-integration theorem.
