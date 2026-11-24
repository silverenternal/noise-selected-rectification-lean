# R7 critical untruncated Mellin-normalizer route: retired

**Date:** 2026-09-16  
**Status:** `retired` as stated; this is a target correction, not a proof of a normalizer asymptotic.

## Retired target

Do not seek a finite additive comparison between the literal critical cutoff
integral

\[
K_L=\int_0^\infty w_{1/2}(t)D(S_L(t))\,dt
\]

and the uncut mass \(\int_0^\infty w_{1/2}(t)\,dt\).

## Reason

The literal weight is

\[
w_{1/2}(t)=t^{-1/2}(1+t)^{-1/2}\sim t^{-1}\qquad(t\to\infty),
\]

so its uncut positive-ray integral is divergent. Consequently that comparison
has no finite right-hand reference quantity. The registered supercritical
integrability theorem applies at exponent `beta > 1/2`, and cannot be
specialized to the critical exponent.

## Correct next object

The admissible finite reference is the root-truncated mass

\[
M(T)=\int_{(0,T]}w_{1/2}(t)\,dt.
\]

The registered theorem
`R7CriticalHeadPrimitiveFullHeadAtom.criticalWeightedDeficit_fullHead_setIntegral_le_two`
provides the upper head-loss inequality \(M(T)-2\le \int_{(0,T]}wD\), once
that elementary difference is written with the exact set-integral algebra.
A full \(K_L\) asymptotic still also requires a uniform tail comparison;
the current tail atom proves only fixed-root integrability.

## Consequence

No manuscript, ledger, novelty, normalizer-asymptotic, probability, or TV
claim may use the divergent uncut mass as a finite comparator.
