# R4 explicit two-contact Gaussian selection: literature-scope audit

Status: **project theorem verified; mathematical-priority status unresolved**.

This is a theorem-scope and source-access audit.  It distinguishes a result
newly constructed and kernel-checked in this repository from a claim that the
underlying mathematics is historically new.  The latter requires a broader
primary-source search than the evidence currently stored here.

## Exact checked project result

`P2TwoContactGaussianSelection.lean` proves, as `epsilon -> 0+`,

```text
quarticCutoffEvidence(epsilon) / totalEvidence(epsilon) -> 1,
```

for the literal residual

```text
r(x) = x^2 (x - 1)^4,
```

the fixed standard Gaussian prior, and the fixed disjoint cutoffs
`[-1/3,1/3]` and `[2/3,4/3]`.  The focused check recorded in
`R4_TWO_CONTACT_GAUSSIAN_SELECTION_CHECK_20260914.md` passed and reports only
the project trust boundary (`propext`, `Classical.choice`, `Quot.sound`).

The proof is not merely a symbolic comparison of monomial models.  It joins
the following facts about the *same actual weighted integral*:

1. an exact literal three-set integral decomposition;
2. a Gaussian-weighted quadratic-cutoff `O(epsilon^(1/2))` upper bound;
3. a positive Gaussian-weighted quartic-cutoff `Omega(epsilon^(1/4))` lower
   bound; and
4. an explicit positive exterior energy gap and an exterior/quartic ratio
   tending to zero.

The formal theorem is therefore a project-created, reproducible explicit
example of normalized higher-order-contact selection.  It is substantially
stronger than the preceding local power bounds *within this repository*,
because it proves a normalized mass limit for one literal globally partitioned
model.  It is not a general multiple-minimum theorem, does not give an exact
leading coefficient for either cutoff, and does not establish NSR-S.

## What the available comparator sources do establish

The existing G1 primary-source audits support the following limited comparison.

| Source | Primary evidence available here | Scope relevant to R4 | Consequence |
| --- | --- | --- | --- |
| Leger--Vialard, *A geometric Laplace method*, arXiv:2212.04376 | source archive `https://export.arxiv.org/src/2212.04376`, SHA-256 in `G1_LEGER_VIALARD_SOURCE_AUDIT_20260912.md` | a single smooth graph with a uniform **quadratic** lower bound | It is a nondegenerate geometric-Laplace benchmark.  Its checked assumptions do not instantiate the quartic degeneracy at `x=1`; it neither proves nor rules out the R4 statement. |
| Minea--Paltanea | recovered primary PDF and Theorems 1--3 audit in `G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md` | compact-interval scalar Laplace limits with ordered isolated maxima and nondegenerate second derivatives | The checked source explains why ordinary isolated quadratic contributions are classical.  The recorded theorem scope does not verify a mixed quadratic/quartic normalized-selection theorem. |
| Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*, arXiv:2608.02626 | secondary metadata only; no current primary theorem text | potentially closest stratified-minimum comparator | No theorem-level inclusion, exclusion, or novelty conclusion about R4 is justified until a primary-text replay succeeds. |

The two monomial scaling laws used by R4 are classical Laplace/change-of-
variables phenomena.  In particular, the powers `epsilon^(1/2)` and
`epsilon^(1/4)` follow from the local squared energies of orders four and
eight.  The repository must not describe those powers, Gaussian integration,
or the elementary ratio argument as a mathematical first.

## Direct source retrieval in this audit

On 2026-09-14 the following bounded requests were issued from the project
directory:

```sh
curl -L --connect-timeout 15 --max-time 45 -sS \
  -o /tmp/leger_r4_src.tar.gz -w '%{http_code} %{size_download}\\n' \
  https://export.arxiv.org/e-print/2212.04376
curl -L --connect-timeout 15 --max-time 45 -sS \
  -o /tmp/ievlev_r4.pdf -w '%{http_code} %{size_download}\\n' \
  https://arxiv.org/pdf/2608.02626
```

Both ended with curl exit `35` (connection reset), HTTP `000`, and zero bytes.
The Ievlev failure matches the recorded recovery audit.  The failed fresh
download does not invalidate the earlier Leger--Vialard source-archive audit,
but it supplies no additional theorem text.  It also cannot be used as
evidence that no earlier result covers R4.

## Claim boundary and next evidence

It is accurate to say that the project has **self-built and formally checked**
an explicit fixed-prior two-contact selection theorem, including the actual
three-region Gaussian integral bridge.  It is not accurate to say that the
theorem is a new mathematical discovery, that no prior high-order Laplace
result covers it, or that it increases the project's publication-level
novelty by any quantified amount.

To turn this into a defensible publication novelty claim requires a targeted
primary-source audit of degenerate/multiple-minimum Laplace asymptotics,
checking hypotheses and conclusions against all of: fixed nonconstant prior,
different even contact orders, a global exterior remainder, and normalized
cutoff mass selection.  Until then the correct status is **unresolved**, not
``new'' and not ``subsumed''.
