# Independent audit: R7 Bras 2022 degenerate-Gibbs comparator

Status: **passed for the bounded source-scope record.** The audit does not
turn this finite comparison into a priority, novelty, or submission result.

## Separate recovery

Direct Crossref and OpenAlex DOI checks for `10.3150/21-BEJ1424` identify
Pierre Bras and the published article. OpenAlex also identifies the arXiv and
HAL author versions. Two separately retrieved PDFs were byte-checked:

| route | check | result |
| --- | --- | --- |
| `https://arxiv.org/pdf/2101.11557` | `%PDF-1.4`, 25 pages, SHA-256 `7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179` | The page-located version in the main record. |
| `https://hal.science/hal-03183003/document` | `%PDF-1.4`, 26 pages, SHA-256 `e0213d9c4294325f523251a5eb0b7a5b3f611d0182e1019fabb3a183f78e7f72` | Independently extracted; contains Theorems 3--6 with the same single/finite-minimum and coercivity structure. |

## Claim check

| Main-record claim | Independent check | verdict |
| --- | --- | --- |
| Theorem 3 requires positive off-ball separation and gives convergence in law. | ArXiv p. 5, items 1--4 and displayed conclusion. | Accurate. |
| Theorem 4 assumes coercivity and one minimizer. | ArXiv pp. 6--7, items 1--2. | Accurate. |
| Theorem 6 assumes coercivity and finitely many minimizers. | ArXiv pp. 7--8, items 1--2. | Accurate. |
| These theorems do not apply to R7's zero line. | Arbitrarily distant R7 zeroes violate Theorem 3; the line contradicts the one/finitely-many premises. | Accurate theorem-level non-inclusion. |
| No escaped-coordinate TV theorem is attributed. | The checked outcomes are convergence in law around fixed minima. | Accurate at the read scope. |

The record stays limited to its checked theorems. It does not establish that
no direct R7 comparator exists. R7 remains `priority_unverified`.
