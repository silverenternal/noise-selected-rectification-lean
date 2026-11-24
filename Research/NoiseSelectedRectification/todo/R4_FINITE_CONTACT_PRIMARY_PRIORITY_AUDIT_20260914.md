# R4 finite-contact selection: primary-source priority audit

Status: **not admissible as a high-originality paper lead**.  The proposed
finite-contact statement is a finite partition and normalization consequence
of the classical one-dimensional degenerate Laplace/Watson mechanism.  This
is a theorem-scope conclusion, not a claim that this audit has exhaustively
established historical firstness of every possible formulation.

This note is deliberately stricter than `R4_TWO_CONTACT_SELECTION_LITERATURE_AUDIT_20260914.md`:
that earlier note correctly kept the *explicit Lean example*'s historical
priority unresolved.  The present audit addresses the later proposed general
theorem in `R4_FINITE_CONTACT_SELECTION_PAPER_BLUEPRINT_20260914.md` and asks
whether it can support the one-week high-novelty submission requirement.

## Candidate compared

For a compact interval `I`, continuous `rho > 0`, and finitely many interior
zeros `z_i` of `r`, suppose

```text
r(z_i+h) = a_i h^(k_i) + o(|h|^(k_i)),    a_i != 0,
```

and `|r|` is separated from zero off disjoint fixed contact neighborhoods.
For

```text
E_eps(A) = integral_A rho(x) exp(-r(x)^2/(2 eps^2)) dx,
```

the blueprint proposes that contacts of maximum order `K=max k_i` alone
remain after normalization, with local coefficients

```text
rho(z_i) |a_i|^(-1/K) integral_R exp(-|u|^(2K)/2) du.
```

The exact literal polynomial/Gaussian example already Lean-checked in this
project remains valid evidence of a reproducible example.  It is not evidence
that this general statement is new.

## Retrieved sources and exact locators

| Source | Primary text retrieved? | theorem/page or exact locator checked | Relevance to the candidate |
| --- | --- | --- | --- |
| A. Erdelyi, *General asymptotic expansions of Laplace integrals*, **Arch. Rational Mech. Anal. 7** (1961), 1--20, DOI `10.1007/BF00250746` | No: publisher DOI request ended with TLS failure and OpenAlex records no OA copy | bibliographic record: Crossref response SHA-256 `c29ebfe47884281eddac69cd6fc60d3c8ea11ce6370bf292106461a6ba61ab85`; OpenAlex response SHA-256 `edb4ef286e50618c170dd35af408d8e8ed77967891cd0fbec536e70e90145464` | Direct classical-primary target for general Laplace expansions.  Since its theorem pages were not obtained, this row is **not** used to claim exact theorem inclusion. |
| NIST DLMF, §2.3(ii), equations (2.3.7)--(2.3.8), §2.3(iii) | Yes: public authoritative mathematical reference webpage | (2.3.7): `q(t) ~ sum a_s t^((s+lambda-mu)/mu)` as `t -> 0+`; (2.3.8): `integral_0^infty e^(-x t)q(t)dt ~ sum Gamma((s+lambda)/mu)a_s/x^((s+lambda)/mu)`.  The page explicitly cites Olver (1997), pp. 71--72 for Watson and pp. 80--88 for Laplace; retrieved page SHA-256 `84f12cc401c542024240d2307fa8946a9462161f3cc642b588614f222220e2d9`. | This is a directly readable theorem-level standard form yielding each smooth finite-order contact contribution after the usual two one-sided substitutions. |
| F. W. J. Olver, *Asymptotics and Special Functions* (Academic Press, 1974; corrected reprint 1997), pp. 71--72 and 80--88 | No local book scan | Exact page locators supplied by the retrieved DLMF notes to §2.3(ii)/(iii) | Standard monograph source for the local generalized-Watson/Laplace calculation.  Its pages must be inspected before any manuscript quotes a theorem number or claims its hypotheses exactly match merely continuous `rho` and an `o`-contact. |
| R. Wong, *Asymptotic Approximations of Integrals* (Academic Press, 1989), §2.2 and Ch. 2 | No local book scan | DLMF §2.3(ii) cites §2.2 for its generalized formula; metadata DOI `10.1016/C2013-0-07651-7` returned by Crossref | Independent standard reference for the same local mechanism; not treated here as a fully replayed primary theorem. |
| B. Minea and E. Paltanea, *Laplace's method for a countable number of maxima*, **Bull. Math. Soc. Sci. Math. Roumanie 58(106)** (2015), 81--94 | Yes: publisher PDF recovered and rendered | Theorems 1--3, printed pp. 83, 87--89; source hash `2bce802a24c2a5846c574aa0d09080495867fe99b60f24091428b45660dcf785`; detailed transcription in `G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md` | It treats countably many *quadratic* maxima and an endpoint residual, hence does not itself contain mixed arbitrary-order contact selection.  It confirms that summing localized Laplace contributions and normalizing them is an established pattern, not a new proof architecture. |

Network record: on 2026-09-14, `arxiv.org`, `export.arxiv.org`, and
`ar5iv.labs.arxiv.org` requests for the Ievlev preprint all ended `curl 35`,
HTTP `000`, zero bytes.  They add no primary evidence.  The present conclusion
does not rely on an inaccessible Ievlev theorem.

## Exact reduction to the classical local law

At one contact, put `x=z+h` and use the large parameter `X=eps^(-2)`.  Under
the usual smooth/monotone version of the contact hypotheses, either half of
the contact can be transformed with

```text
t = r(z+h)^2/2 = (a_i^2/2)|h|^(2 k_i)(1+o(1)).
```

The transformed density has leading form

```text
q_i(t) = rho(z_i) (1/(2 k_i)) (a_i^2/2)^(-1/(2 k_i))
         t^(1/(2 k_i)-1)(1+o(1))
```

on each side.  DLMF (2.3.7)--(2.3.8), with its `lambda/mu=1/(2k_i)`, gives
the side contribution.  Adding the two sides gives exactly

```text
E_eps(U_i) ~ eps^(1/k_i) rho(z_i)|a_i|^(-1/k_i)
             integral_R exp(-|u|^(2k_i)/2) du.                 (L_i)
```

For the blueprint's weaker `o`-contact formulation, one need not assert the
change-of-variable hypotheses of the cited source.  Direct rescaling and the
two-sided bounds from `r(z+h)/(a_i h^k_i) -> 1`, followed by dominated
convergence, prove the same `(L_i)`.  Thus the weaker formulation is not a
new phenomenon outside the local law; it merely uses a shorter elementary
proof instead of a smooth coordinate substitution.

There are only three remaining operations:

1. finite additivity over the fixed disjoint neighborhoods;
2. `eps^(1/k_i)=o(eps^(1/K))` for `k_i<K`; and
3. the exterior bound `O(exp(-eta^2/(2 eps^2)))`.

All are elementary consequences of the candidate's own compactness and
positive-gap assumptions.  Division by the positive leading finite sum then
produces the asserted discrete weights.  No nonlocal geometry, parameter
uniformity, coalescence regime, sharp remainder, or new measure-theoretic
ingredient remains.

## Inclusion matrix and decision

| Candidate feature | Covered by retrieved source evidence? | Precise decision |
| --- | --- | --- |
| One finite-order local contact has `eps^(1/k)` leading scale and Gamma integral | Yes | DLMF (2.3.7)--(2.3.8) gives the general endpoint power-law form; the displayed reduction maps the contact to it under standard smooth hypotheses. |
| Positive continuous prior enters as its value at the contact | Yes for standard local law; direct proof under the blueprint's continuity level | The leading transformed density is `rho(z_i)` times the power density; direct rescaling removes any residual regularity concern. |
| Different finite orders compete and maximal orders survive normalization | Yes as a finite-sum corollary | This uses only the ordering of powers after applying the local law contact by contact. |
| Fixed exterior remainder is negligible | Yes as an elementary bound | The proposed `eta>0` makes it exponentially small, much smaller than every contact power. |
| Exact full candidate theorem is printed verbatim in a retrieved primary paper | No | Do not state a bibliographic `subsumed by Theorem X` claim.  The lack of verbatim retrieval does not turn this routine composition into a high-novelty contribution. |
| A stronger, potentially publishable R4 direction | Not supplied by this theorem | It would need a genuinely new feature: a coalescing/contact-transition family with uniform asymptotics, a noncompact/countable selection theorem with sharp necessary-and-sufficient tail criterion, a multidimensional singular geometry beyond supplied resolution data, or a new quantitative remainder/stability result. Each requires a separate primary-source audit. |

## Claim rule for the sprint

The manuscript may cite the project Lean result as an **explicit formally
verified example** and may use the finite-contact theorem as standard
background or a preliminary proposition after providing proof and citations.
It must not describe the finite-contact selection rule, its `eps^(1/k)`
scaling, or its maximum-order selection consequence as a first theorem,
high-originality contribution, or sufficient basis for a Q2 submission.

This is a negative lead-selection decision, not a statement about NSR-S,
R2, G2, or the project-wide theorem.  It also does not alter any ledger status.
