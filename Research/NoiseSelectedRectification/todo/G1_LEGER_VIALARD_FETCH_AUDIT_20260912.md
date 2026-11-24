# G1 Léger--Vialard source-fetch audit (2026-09-12)

The DOI landing page for *A Geometric Laplace Method* was reachable and
identified the article PDF URL, but the journal server returned an HTML error
page instead of a PDF when the PDF URL was fetched. The downloaded response
had SHA-256 `00535048c9aa1ccda78d49d5f5698f8251ed8a58058d5bf66e1cbf28f392a87e`
and was rejected by `pdftotext` as non-PDF. No theorem-level claim is based
on that response.

The repository theorem-number matrix remains the indirect locator: it records
a one-global-graph geometric Laplace theorem with uniform nondegenerate tube,
remainder/gap, and regularity-envelope hypotheses. That is sufficient for the
existing negative comparator screen, but this row is **source-fetch limited**
until the primary article text can be obtained and checked.

G1-1 and G1-2 remain `in_progress`; no priority or novelty conclusion is drawn
from the failed PDF fetch.
