# R7 De Bortoli--Desolneux primary-comparator audit (2026-09-15)

Status: **passed as a bounded theorem-page comparison; priority remains
unverified.** This is a comparison with the recovered v1 preprint only.  It
does not establish exhaustive coverage, originality, Q2 suitability, or
submission readiness.

## Recovered source

Valentin De Bortoli and Agnes Desolneux, *On quantitative Laplace-type
convergence results for some exponential probability measures, with two
applications*, arXiv:2110.12922v1, submitted 25 October 2021.

The primary v1 PDF was recovered on 2026-09-15 from

```text
https://arxiv.org/pdf/2110.12922v1
```

It is an unencrypted, 59-page letter-size PDF with SHA-256

```text
411fcaa6aebc9a2574323b63fc8035221755fae456788e098e35bc9aa15e0408
```

The arXiv v1 abstract page identifies the authors, title, and v1 submission
date.  The rendered PDF was read at printed pp. 6--9, which contain the
normalized laws, H1--H2, Theorems 1 and 3, and Corollaries 2 and 4.  Its
proof was additionally inspected at printed p. 26, where compactness of the
zero set is used to choose the required bounded neighborhood.

## Objects compared

For `F : R^d -> R^p`, an integer `k`, and small `epsilon`, the source studies
the normalized Lebesgue-density law

```text
pi_epsilon(dx) proportional to exp(-||F(x)||^k / epsilon) dx,
```

and its weighted version `pi_epsilon^Psi` with an additional nonnegative
weight `Psi`.  Its stated limiting measure is the normalized Hausdorff
measure on `F^(-1)(0)` weighted by `Psi/JF`.

For the smooth scalar R7 base family, take

```text
F_alpha(x,y) = exp(-x^2/2) (1+x^2)^alpha y,
Psi(x,y) = exp(-(x^2+y^2)/2),
k = 2,
```

and identify the source parameter with `2 epsilon_R7^2`; irrelevant Gaussian
normalizing constants cancel.  Thus the source's weighted law is genuinely
adjacent to R7's normalized object, rather than merely a scalar-integral
comparison.  The fixed-codimension R7 extension is still further outside its
scalar/smooth setup when its Borel matrix coefficient is arbitrary.

## Theorem-page comparison

| Source locator | Printed hypothesis or conclusion | R7 consequence |
| --- | --- | --- |
| p. 6, display (2), definition of `pi_0`, H1 | H1 requires `F` smooth, `JF` nonzero at every zero, and constants `m, alpha, R > 0` with `||F(x)|| >= m ||x||^alpha` whenever `||x|| >= R`. The text explicitly notes this imposes growth at infinity. | Although `JF_alpha(x,0)>0` at every finite R7 base point, `F_alpha(x,0)=0` for all `x`. Hence the displayed growth inequality fails along the unbounded zero line. It also makes `F_alpha^(-1)(0)` noncompact, whereas H1 implies compactness of that set. |
| pp. 6--7, Theorem 1 and Corollary 2 | Under H1, Theorem 1 gives convergence of expectations against its allowed continuous tests and a quantitative bound for tests Lipschitz on a bounded open set containing `F^(-1)(0)`. Corollary 2 gives `W_1(pi_epsilon,pi_0) <= A_1 epsilon^(1/k)`. | R7 cannot meet H1 or provide the theorem's bounded neighborhood of its full zero line. The conclusion is tight limiting-law/Wasserstein convergence, not an escaped-coordinate or total-variation result. |
| p. 8, H2 and Theorem 3 | H2 permits a continuous positive-on-the-zero-set weight `Psi`; Theorem 3 retains H1 and gives the analogous weighted expectation bound. | The Gaussian R7 factor can serve as an admissible `Psi` in isolation, but it does not repair H1's impossible lower growth bound for `F_alpha`. For `alpha>1/2`, the formal R7 zero-line density `Psi/JF_alpha=(1+x^2)^(-alpha)` is integrable; this does not remove the source's H1 or bounded-neighborhood premises. |
| pp. 8--9, Corollary 4 | With H1, H2, and Lipschitz `Psi`, the weighted law satisfies `W_1(pi_epsilon^Psi,pi_0^Psi) <= A_2 epsilon^(1/k)`. | No total-variation assertion, normalized escape coordinate, residual normal-coordinate law, critical sign law, or fixed-codimension determinant-weighted joint limit is stated. |
| p. 26, proof of Theorem 3 | The proof says, "Since `F^(-1)(0)` is compact" before selecting a positive-radius bounded neighborhood inside `U`. | This identifies a used proof boundary as well as a displayed premise; R7's complete zero line cannot enter that construction. |

## P/U/N/S screen

| Feature | Source at checked scope | R7 consequence |
| --- | --- | --- |
| P: normalized small-noise probability law | yes, including a weighted version | substantive adjacent overlap |
| U: attained noncompact minimum fibre or mass allowed to escape along one | no | H1 forces the zero set compact; the theorems require a bounded neighborhood containing it |
| N: transverse coercivity may deteriorate only at infinity | no | H1 instead gives global lower growth of `F`; R7 is exactly zero at arbitrarily large points of its minimum line |
| S: escaped-coordinate conclusion, especially TV | no | the checked conclusions are expectation convergence and `W_1` bounds to a tight zero-set law |

## Replay and disposition

```sh
curl -L --fail --silent --show-error \
  https://arxiv.org/pdf/2110.12922v1 \
  -o /tmp/r7_debortoli_desolneux_2110.12922v1.pdf
sha256sum /tmp/r7_debortoli_desolneux_2110.12922v1.pdf
pdfinfo /tmp/r7_debortoli_desolneux_2110.12922v1.pdf
pdftotext -layout /tmp/r7_debortoli_desolneux_2110.12922v1.pdf -
```

This is a finite theorem-level non-inclusion: the source has a close weighted
normalized-law formalism, but its compact-zero-set/growth condition excludes
the R7 mechanism before either theorem can be instantiated, and its metric is
Wasserstein rather than total variation.  It does not rule out another source
with a noncompact, tail-degenerate zero fibre.  R7 remains
`priority_unverified`.
