# QT03: same local map, different limiting entrance-time atom

Regenerate from the repository root:

```bash
python3 Research/NoiseSelectedRectification/outputs/QTDS_Submission_Package/working-assets/qtds_bump_entrance.py
```

From the root directory of an extracted review ZIP, instead run:

```bash
cd figure-source
python3 qtds_bump_entrance.py
```

Outputs: `qtds_bump_entrance.pdf` (vector figure), `qtds_bump_entrance.png` (inspection preview), `qtds_bump_entrance.csv` (61 thresholds per profile), and `qtds_bump_entrance_metadata.json` (parameters, estimates, and versions). The `.py` file is the editable figure source. This figure is included in the internal working review manuscript; it has not received independent human review or author approval.

We use `g1(x)=sin(pi*x)` and `g2(x)=(1+10χ(x))g1(x)`, where `χ(x)=exp(1−1/(1−z²))` for `|z|<1`, zero otherwise, and `z=(x−7/24)/(1/24)`. Thus χ has support `[1/4,1/3]`, is `C∞`, and the profiles agree near zero and all their roots. For the mathematical comparison and its proof boundary, see `Research/NoiseSelectedRectification/manuscript/QTDS/QT_BRANCH_REVIEW_20261124.md` from the repository root, or `../audit/QT_BRANCH_REVIEW_20261124.md` from the extracted review ZIP's `figure-source/` directory.

The figure uses the existing manuscript's *limiting* scaled entrance time `T_a=h_a(U)`, where `h_a(u)=0` exactly for `|u|≤a`. It displays the exact formula for the atom at zero, numerically integrated:

`P(T_a=0) = E[erf(a sqrt(1+g(X)^2)/sqrt(2))/sqrt(1+g(X)^2)] / E[1/sqrt(1+g(X)^2)]`, `X∼N(0,1)`.

The upper panel compares the two probabilities, the lower displays their signed difference, and no finite-noise simulations are claimed. At `a=0.5`, the values are approximately `0.4498042927` and `0.4520897435`; their difference is approximately `0.0022854508`. The proof independently shows a strict difference for all sufficiently small positive thresholds; the plot is numerical corroboration at a finite grid, not a proof of the sign for every plotted `a`.

Integration uses SciPy `quad`, separately on intervals split at the bump support and midpoint, with Gaussian integration truncated to `[-10,10]`. The full Gaussian tail beyond that interval is at most `1.524e−23`; because each normalizer or numerator integrand is bounded in magnitude by the normal density, this also bounds the absolute truncation error in each unnormalized integral. Comparing requested per-interval tolerances `1e−12` and `2e−10` gives a largest probability difference `3.21e−13` across the reported grid; the largest estimated quadrature absolute error at `1e−12` is `2.28e−12` for an individual numerator or normalizer. QUADPACK estimates and the observed refinement differences are **not certified error bounds**, and no additional accuracy is inferred from them. The computed normalizers are about `0.8346268421` and `0.8182571748`, keeping the normalization safely away from zero.

On 2026-11-24 the script was copied to a fresh temporary directory and run
again on this host. Its regenerated CSV matched the working CSV byte for
byte. This checks reproducibility on that environment, not independent
human verification or a certified quadrature error bound.
