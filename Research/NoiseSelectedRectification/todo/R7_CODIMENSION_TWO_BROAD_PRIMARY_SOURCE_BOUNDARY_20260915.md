# R7 codimension-two broad primary-source boundary (2026-09-15)

Status: **a finite broad discovery replay and seven readable theorem-page
comparisons were completed.  None of the checked statements directly
subsumes the current exact codimension-two R7 theorem.**  This is a bounded
source-recovery result, not an exhaustive literature conclusion.  It makes
no priority, originality, Q2, or submission-readiness claim.

## Exact object and P/U/N/S pass condition

The comparison object is the exact three-dimensional family in
`manuscript/r2_beta_phase/log_tail_codimension_two_escape_extension.tex`:

```text
F_b(x,y) = exp(-x^2/4) b_s(|x|) y,     y in R^2,
Pi_(b,e)(dx dy) proportional to exp(-|F_b(x,y)|^2/(2 e^2)) phi_1(x)phi_2(y) dx dy,
N_0 = R x {0,0},                       0 < c0 <= b_s <= c1.
```

The theorem proved for this displayed Borel-coefficient family has
normalizer scale `e^2 sqrt(log(1/e))`, a reciprocal-square branch sign
ratio, and a total-variation limit for the cumulative escape coordinate and
`F_b/e`.  It is not a general noncompact-fibre theorem.

For a source theorem to be counted as a direct inclusion here, its displayed
hypotheses and conclusion jointly need all four conditions below.

| label | requirement |
| --- | --- |
| P | a normalized small-noise/Laplace/Gibbs probability object |
| U | a fixed noncompact minimum fibre, or leading mass that is allowed to escape along such a geometry |
| N | transverse coercivity permitted to deteriorate along that fibre at infinity |
| S | a scaled escape-law conclusion sufficient for the claimed normalized marginal/joint law (the R7 result is total variation) |

The constant admissible member `b_+=b_-=1` is the common finite
non-instantiation witness: `N_0` is an unbounded line and the normal Hessian
is `exp(-x^2/2) I_2`, positive at every finite `x` with infimum zero along
the line.  A compact-minimum theorem therefore cannot be instantiated merely
by calling this a smooth manifold.

## Broad discovery replay

The following requests completed on 2026-09-15.  Their retained payloads
were used only to triage titles and links; metadata is not treated as theorem
content.

| query | retained payload SHA-256 | outcome |
| --- | --- | --- |
| OpenAlex: `Laplace asymptotics noncompact manifold minima escape mass` | `106690703ddbd48801737848b685b8a5e15523b49c33776d4823b35d0155bf5c` | Top results were principally geometry/physics and did not provide an additional theorem-text candidate after title/venue triage. |
| Crossref: `Laplace method noncompact manifold minima normalized measures escape infinity` | `d76d9b0640b8b26e81f0ae77e0d2ab8abca58258961af29c8ba96b9bf463a65b` | Results were dominated by unrelated infinity-Laplace and biomedical records; none was elevated from metadata to theorem evidence. |
| Crossref: `Gibbs measure escape mass noncompact zero temperature` | `4f590306e4778604d258805b4227fdf7112106a557dcc0adc9ced546e833496c` | Returned symbolic zero-temperature work and non-asymptotic uses of the words; the readable relevant symbolic result is included below. |

Replay commands:

```sh
mkdir -p /tmp/r7-codim-broad-20260915
curl -L --fail --silent --show-error --get 'https://api.openalex.org/works' \
  --data-urlencode 'search=Laplace asymptotics noncompact manifold minima escape mass' \
  --data-urlencode 'per-page=100' \
  --data-urlencode 'select=id,doi,title,publication_year,authorships,open_access,primary_location' \
  -o /tmp/r7-codim-broad-20260915/openalex_laplace_noncompact.json
curl -L --fail --silent --show-error --get 'https://api.crossref.org/works' \
  --data-urlencode 'query.bibliographic=Laplace method noncompact manifold minima normalized measures escape infinity' \
  --data-urlencode 'rows=100' --data-urlencode 'select=DOI,title,author,published,link' \
  -o /tmp/r7-codim-broad-20260915/crossref_laplace_noncompact.json
curl -L --fail --silent --show-error --get 'https://api.crossref.org/works' \
  --data-urlencode 'query.bibliographic=Gibbs measure escape mass noncompact zero temperature' \
  --data-urlencode 'rows=100' --data-urlencode 'select=DOI,title,author,published,link' \
  -o /tmp/r7-codim-broad-20260915/crossref_gibbs_escape.json
sha256sum /tmp/r7-codim-broad-20260915/*.json
```

An additional OpenAlex Gibbs request received HTTP 429.  It is intentionally
not included as a negative result and was not used to infer anything.

## Readable primary theorem table

`yes` means that the feature was read in the cited theorem pages; `no` means
it is absent or contradicted at that scope; `adjacent` means a superficially
similar object with the wrong geometry, rather than a direct pass.

| primary text and pages read | P | U | N | S | concrete P/U/N/S decision |
| --- | --- | --- | --- | --- | --- |
| Hwang, *Laplace's Method Revisited* (1980), printed pp. 1179--1180, Theorems 2.1 and 3.1 | yes | no | no | no | It normalizes a probability measure, but assumes finite minima or finitely many **compact** smooth components with nonzero normal Hessian determinant and concludes ordinary weak convergence.  The constant-branch witness violates compactness and uniform normal control. |
| Bolthausen, *Laplace Approximations ... Part II* (1987), printed pp. 203--205, Theorems (6.2)--(6.3) | yes | no | no | no | Section 6 assumes a nonvoid compact maximizing set and gives a weak limiting law supported on it.  It cannot instantiate the unbounded line or produce R7's escape-coordinate TV law. |
| Piterbarg--Fatalov, *The Laplace Method for Probability Measures in Banach Spaces* (1995), printed pp. 1167--1172, Theorems 3.3--3.4 | no | no | no | no | The manifold `M` is compact by the stated lemma and the conclusion is a scalar integral expansion; the boundary theorem has finitely many minimizers.  It has no normalized escaped law. |
| Fatalov, *Exact Laplace-type asymptotic formulas ...* (2017), printed pp. 463--468, Condition B.2, Theorem 3, Lemma 5 | no | no | no | no | The abstract Gaussian theorem requires a compact one-dimensional minimizer manifold and yields a scalar probability asymptotic.  Its application uses a compact curve. |
| Richter, *Laplace-Gauss Integrals ...* (1985), printed pp. 257--266, Theorems 1--3 | no | adjacent | no | no | It treats prescribed moving Borel sets whose distance tends to infinity under a fixed Gaussian law.  That is escape of an event, not a normalized likelihood law with a fixed zero fibre or tail-degenerate normal direction. |
| Bras, *Convergence Rates of Gibbs Measures with Degenerate Minimum* (2022 author version), pp. 5--8, Theorems 3--6 | yes | no | no | no | It gives normalized Gibbs laws near one or finitely many fixed wells; its positive off-ball gap/coercivity and finite-minimum hypotheses fail on `N_0`.  Conclusions are weak local scaling laws. |
| Freire--Vargas, *Equilibrium States and Zero Temperature Limit ...* (2018 author version), pp. 1--13, Theorem 1 and tightness proof | yes | adjacent | no | no | The state space is noncompact/countable, but summability and coercivity prove tightness and accumulation points.  There is neither continuous normal geometry nor an escape-law conclusion. |

The detailed source hashes and page transcriptions are retained in the
respective records:

* `R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_PRIMARY_SOURCE_RECOVERY_20260915.md`
  (Bolthausen PDF SHA-256
  `cecc604bbbdf2481da0d10a9211c895d1365f143f1f602e3da6ca28aded9750b` and
  Hwang PDF SHA-256
  `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`);
* `R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`
  (PDF SHA-256
  `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a`);
* `R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_PRIMARY_COMPARATOR_20260914.md`
  (PDF SHA-256
  `5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`);
* `R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`
  (PDF SHA-256
  `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`);
* `R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md`
  (PDF SHA-256
  `7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179`);
* `R7_FREIRE_VARGAS_2018_NONCOMPACT_GIBBS_TIGHTNESS_COMPARATOR_20260915.md`
  (PDF SHA-256
  `632af5539ff3f542ce10727f790be35d923630ce842142eb3abc09dcbf57f8e1`).

## Honest disposition

Every readable theorem above fails at least one necessary P/U/N/S condition;
the closest normalized compact-manifold results fail `U`, and the closest
literal escape-to-infinity result fails `P`, `N`, and `S`.  This proves only
non-instantiation of the checked statements by the exact R7 family.  It does
not prove that an unread or undiscovered theorem fails the pass condition,
does not show that R7 subsumes any source, and does not establish novelty or
priority.  The R7 direct-source and priority gates remain **open**, with
status **`priority_unverified`**.
