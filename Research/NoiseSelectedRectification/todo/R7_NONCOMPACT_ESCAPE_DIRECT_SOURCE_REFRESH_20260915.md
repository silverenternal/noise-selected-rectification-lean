# R7 fresh direct noncompact-escape source screen

Status: **a finite, reproducible metadata screen found no new readable
primary theorem satisfying the R7 joint pass condition.** This is a discovery
boundary only. It neither proves that such a theorem does not exist nor
changes R7's `priority_unverified` status.

## Target and pass condition

The target is the fixed Gaussian family in
`manuscript/r2_beta_phase/log_tail_main.tex`. Its likelihood rate has the
noncompact zero line `N = {(x,0): x in R}`; its positive finite-point normal
coefficient decays only along `N` as `|x| -> infinity`; and its escape phases
give a normalized escaping-coordinate total-variation law. A candidate was
retained for theorem recovery only if one displayed theorem could jointly
address:

1. a fixed noncompact minimum/zero set, or leading mass escaping to infinity;
2. a normalized small-noise/Laplace probability measure;
3. normal coercivity permitted to deteriorate at infinity; and
4. an escaping normalized law (or an explicitly equivalent conclusion).

An unbounded domain, a scalar Laplace asymptotic, or a noncompact state space
alone is not a pass.

## Fresh queries and reproducibility

All requests completed on 2026-09-15. The retained JSON payloads are local
discovery evidence; their titles and metadata were used only for screening,
never as theorem content.

| provider and query | retained response | SHA-256 | screen result |
| --- | --- | --- | --- |
| OpenAlex `noncompact minima Gibbs measures Laplace asymptotics` | `/tmp/r7_search_nonc_gibbs_20260915.json` | `7576c28cbbf4f24be494594b899e1bff6e58610854d6a20c991e8bb4f11da85e` | Results were dominated by unrelated physics, numerical analysis, and PDE records. No new theorem-text candidate passed title/venue triage. |
| OpenAlex `escape of mass Gibbs measures zero temperature` | `/tmp/r7_search_escape_gibbs_20260915.json` | `f9ffc4539216b37c4933c7e642415a142261128b4f8bbd74843a29a142d11fbd` | Returned dynamical/metastability and unrelated physical escape records, not an R7-type Laplace theorem. |
| OpenAlex `Laplace method unbounded manifold minima` | `/tmp/r7_search_unbounded_manifold_20260915.json` | `cd7ff33591fa64ebc1bad2a0f75b0efdd5c724c416d09a89c650702da8cf51e4` | Returned infinity-Laplace PDE and geometric-manifold material; no direct normalized escape candidate. |
| Crossref `noncompact minimum Gibbs measure Laplace asymptotic` | `/tmp/r7_crossref_noncompact_gibbs_20260915.json` | `65046bfb811118d8bacb1105d50b735c25e82e9517dbfa1609c026889bf8d8c2` | The relevant lexical hits were Fatalov 2017, Richter 1985, Bras 2022, and non-asymptotic Laplace-transform/PDE items. The first three are already theorem-page audited in this repository. |
| Crossref `escape to infinity Gibbs measure zero temperature` | `/tmp/r7_crossref_escape_gibbs_20260915.json` | `8d8e3c90ef40ff70fba8342772730de639e3bb68e75b792eb8163dea86a314f0` | The recognizable mathematical hits were symbolic zero-temperature Gibbs work, already bounded by the Freire--Vargas comparator, plus unrelated uses of the words `escape`, `zero`, or `infinity`. |

Replay commands:

```sh
curl -L --fail --silent --show-error \
  'https://api.openalex.org/works?search=noncompact%20minima%20Gibbs%20measures%20Laplace%20asymptotics&per-page=50&select=id,doi,title,publication_year,authorships,open_access,primary_location' \
  -o /tmp/r7_search_nonc_gibbs_20260915.json
curl -L --fail --silent --show-error \
  'https://api.crossref.org/works?query.bibliographic=noncompact%20minimum%20Gibbs%20measure%20Laplace%20asymptotic&rows=100&select=DOI,title,author,published,link' \
  -o /tmp/r7_crossref_noncompact_gibbs_20260915.json
sha256sum /tmp/r7_{search_nonc_gibbs,search_escape_gibbs,search_unbounded_manifold,crossref_noncompact_gibbs,crossref_escape_gibbs}_20260915.json
```

## Disposition of mathematical hits

| metadata hit | disposition |
| --- | --- |
| Fatalov, *Exact Laplace-type asymptotic formulas for the Bogoliubov Gaussian measure: The set of minimum points of the action functional* (2017), DOI `10.1134/S0040577917060071` | Already read, independently audited, and manuscript-integrated as `R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_PRIMARY_COMPARATOR_20260914.md`. It is not re-counted as fresh source evidence. |
| Richter, *Laplace-Gauss Integrals ...* (1985), DOI `10.4171/zaa/151` | Already recovered at theorem-page level in `R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`. |
| Bras, *Convergence rates of Gibbs measures with degenerate minimum* (2022), DOI `10.3150/21-BEJ1424` | Already recovered, independently audited, and manuscript-integrated. Its fixed finite-well setting fails the R7 pass condition. |
| Symbolic zero-temperature Gibbs records | Do not infer a continuous noncompact Laplace conclusion from metadata. The closest recovered adjacent setting remains the separately theorem-audited Freire--Vargas equilibrium-state source. |
| `Finiteness of Gibbs measures on noncompact manifolds with pinched negative curvature` (2018), DOI `10.5802/aif.3167` | Title concerns finiteness of geometric-dynamical Gibbs measures, not a small-noise/Laplace asymptotic or normalized escape law. It fails title-level relevance and was not represented as theorem evidence. |

## Route decision

The finite screen yielded no new primary theorem to read, no new
non-subsumption result, and no manuscript edit. It closes this exact metadata
query batch as **screened without a direct candidate**, while leaving the
broader direct-comparator gate open. Further work must recover a source whose
abstract or theorem text actually indicates all four pass features, rather
than repeat broad lexical queries. R7 remains `priority_unverified`.
