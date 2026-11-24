# Joannides–Le Gland author report: exact applicability and a rank-assumption question

Status: internal mathematical/source audit, 2026-11-24. This is **not** independent human review, a historical-priority finding, or an assessment of the 2002 published text. The source inspected is the [1999 authors' INRIA report RR-3675](https://inria.hal.science/inria-00072997/file/RR-3675.pdf), locally `reference-evidence/Joannides_LeGland_INRIA_RR3675_1999.pdf`, SHA-256 `19923b905eace52d33b3d27c4ee83efc7c27e187941dd0f4cc8c6261df6f3471`. The HAL cover identifies a research-report version; equality with the later journal article's complete hypotheses or statements is unverified.

## What was visually checked

The report uses an unusual font encoding, so PDF page images, not extracted text, were read. PDF page numbers below include the HAL cover; printed page 1 is PDF page 6.

| Report location | Statement visually checked |
|---|---|
| printed p. 1, PDF p. 6 | Gaussian white-noise observation, prior, posterior likelihood and contrast; the contrast has a random noise-linear term. |
| printed p. 2, PDF p. 7 | The discussion focuses on nonidentifiability and describes the minimum set as a submanifold; it attributes this to Assumption C. |
| printed pp. 3–5, PDF pp. 8–10 | `Theta` compact; A and B impose bounded integrated derivatives and a Lipschitz second derivative; the displayed C says `M_alpha` lies in `int Theta` and `I(y)` has a constant rank `k` **for every `y` in `M_alpha`**. The following sentence invokes the rank theorem to identify dimension `p-k`. Remark 3.3 discusses different dimensions/minimum-rank dominance as a possible generalization. |
| printed pp. 6–8, PDF pp. 11–13 | D gives a continuous prior density; the limiting measure contains the inverse normal Fisher determinant and a random Gaussian-field factor. Theorem 4.1 states BL convergence **in observation-law probability** under A–D and positive prior. The proof sketch uses a tubular neighborhood and defines the normal-coordinate integral. |
| printed pp. 9–10, PDF pp. 14–15 | E is an envelope condition. Theorem 5.3 gives a weighted joint convergence in probability; Corollary 5.5 gives projected TV and weighted normal-coordinate conclusions. These are not blanket ambient posterior TV convergence. |
| printed p. 12, PDF p. 17 | The target-motion example uses a noncompact ray and states that results extend there with modifications. Its applicability should not be summarized as “no noncompact example.” |
| printed pp. 14–15, PDF pp. 19–20 | The proof of Lemma 3.4 uses the asserted normal bundle and a tubular neighborhood. |

The authors' interpretations and mathematical inferences below are distinguished from the displayed text. The full journal version and any later correction were not read.

## Literal instantiation of the QTDS model

Take the report's observation horizon `T=1`, parameter `theta=(s,y)`, `m_t(theta)=F_g(s,y)=(yg(s),y(y-1))` independent of `t`, and `alpha=(0,0)`. Then `m_t(alpha)=0`, the information contrast is `|F_g(theta)|^2/2`, and the Fisher matrix is `I(theta)=DF_g(theta)^T DF_g(theta)`. Thus the map and the quadratic contrast have an exact algebraic embedding in the report's observation model. This is an algebraic match, not yet an application of its theorem.

1. **No unmodified compact parameter domain satisfies C for the full sheet.** Let any compact `Theta` contain a sheet point `(s0,0)` in its interior, keep the literal map `F_g` on `Theta`, and let the true parameter be a zero of `F_g`. The set `S={s:(s,0) in Theta}` is nonempty and compact. At its maximum `s*`, `(s*,0)` lies on `partial Theta`: otherwise a small open ball in `Theta` would contain a larger sheet coordinate. Since `F_g(s*,0)=0`, the minimum set meets the boundary, contrary to C. This applies even if `g` has no roots. A truncated Gaussian prior does not fix it. Modifying the forward map away from a compact sheet segment or using another compactification is a new construction whose hypotheses and transfer error must be established separately.
2. **The full mixed fibre fails the single-rank premise when simple roots exist.** On `(s,0)`, `DF_g=[[0,g(s)],[0,-1]]` has rank one. At a simple zero `z` of `g`, `DF_g(z,1)=[[g'(z),0],[0,1]]` has rank two. Hence the exact whole zero set has rank one on its sheet and rank two on its isolated points. Remark 3.3 already points out minimum-rank dominance in a possible multi-dimensional extension, but does not itself state a theorem supplying this paper's untruncated countable mixed-fibre proof.
3. **The positive-sheet local integrand agrees formally.** At `(s,0)`, the vertical normal direction has Fisher eigenvalue `1+g(s)^2`; the normal precision determinant factor in the report becomes `(1+g(s)^2)^(-1/2)`. If the noise field were identically zero, its random exponential factor would be one, so after applying the Gaussian prior and integrating the normal coordinate the displayed symbolic formula has the same sheet weight as the QTDS `nu_g`. The conditional normal density would likewise match the QTDS `H_g`. This is a term-by-term algebraic comparison of formulas, not an asserted derivation from Theorem 4.1 or 5.3.
4. **Zero noise realization is not licensed by convergence in probability.** The report proves convergence in `P_alpha^eps`-probability of random conditional measures. Evaluating its conclusion at the exactly noiseless observation path is a null-event specialization, for which that statement by itself gives no pointwise guarantee. Even elementary `X_eps=1_{|Z|<=eps}` converges to zero in probability for a standard Gaussian `Z` while `X_eps(0)=1` for every `eps`; versions may also be changed on null paths. In the constant-signal embedding above, the exact zero path has a transparent likelihood, but verifying its deterministic limit requires a separate pathwise/uniform argument or direct integral proof. This is a logical limitation of the stated mode of convergence, **not** a claim that the desired QTDS limit is false or cannot be derived by stronger means.
5. **What a legitimate localization route must add.** It would need a geometrically valid compact constant-rank extension or local theorem, an argument for the deterministic zero-observation path (not merely convergence in probability), exact passage back to the original physical integral, a Gaussian sheet-tail estimate uniform after normalization, and a summable `O(eps^2)` estimate for the actual countably many isolated-root cells plus the complement. The current manuscript derives these for its explicit assumptions; a reviewer may be able to replace some arguments by established results, but the displayed report theorem alone does not furnish those extra inputs. The report's own noncompact ray example is a substantial precedent, not a general theorem covering every such extension.

The general-continuous-profile branch criterion in the working appendix is broader still: it permits non-smooth `g`, arbitrary positive-measure or fractal zero sets and degenerate roots, while the report assumes differentiability and a regular normal bundle for its stated formula. Thus it also is not a literal instantiation of the report's displayed hypotheses. No implication or non-implication by some other theorem or proof combination is asserted.

## A precise Assumption C interpretation question for expert review

The following is a **logical stress test of the printed 1999 report**, not a claim about the 2002 journal article or its authors' intended hypotheses. It satisfies the nonidentifiable setup `M_alpha != {alpha}` and even has `M_alpha` a smooth zero-dimensional submanifold. It appears to satisfy the displayed A–E and positive-prior conditions while challenging the printed sentence that C, by itself, yields dimension `p-k`.

Let `T=1`, `Theta=[-2,2]^2`, `alpha=(0,1)`, and for every `t` put

```
m_t(u,v) = (u, (v^2-1)^3).
```

Choose the prior density `p(u,v)=c (4-u^2)_+ (4-v^2)_+`, with the normalizing constant `c>0`. Let the envelope for E be `W(r)=1`.

| Requirement | Verification |
|---|---|
| Introductory signal and `Theta` | `Theta` is compact with nonempty interior; the time-constant polynomial signal is measurable and of finite energy. `m_t(alpha)=0`. |
| A | Its first parameter derivative is continuous and bounded on compact `Theta`, so the integrated uniform bound holds. |
| B | Its second derivative is continuous and bounded; its third derivative is bounded on `Theta`, giving the displayed Lipschitz bound on the second derivative. |
| Literal C | `M_alpha={(0,-1),(0,1)}` lies in `int Theta`. At both points `I=diag(1,0)`, hence the rank on **all of M** is the same `k=1`. The observation model is nonidentifiable because the two parameters give the same signal. |
| D and positivity | `p` is continuous on `R^2`, supported on `Theta`, normalizes to a probability density, and is positive at both points of `M_alpha`. |
| E | `W=1` is nondecreasing and at least one; the displayed Gaussian moment and exponential-decay conditions hold, and multiplicativity holds with `c_W=1`. |

For this example `p=2` and `k=1`, but `M_alpha` is a **zero-dimensional** two-point submanifold, not a one-dimensional manifold. Indeed `(v^2-1)^3` has derivative `6v(v^2-1)^2`, so the derivative is zero at both points; off them the Fisher rank generally jumps. The actual tangent space to a point is `{0}` and its actual normal space is `R^2`; the Fisher matrix restricted to this normal space is singular. Consequently the report's subsequently displayed invertible `k`-dimensional normal matrix and normalized measure on a `(p-k)`-dimensional `M_alpha` are not defined as written for this example. This challenges **the claimed implication from the literal rank-on-M wording**, rather than furnishing a counterexample to a theorem amended with the intended regularity assumption.

There is an important interpretive qualification: the introduction says the authors address the case in which `M_alpha` is a submanifold, and the later proof consistently uses a smooth `(p-k)`-dimensional manifold, tangent-kernel equality and a tubular neighborhood. They may intend “`M_alpha` is already a `(p-k)`-dimensional regular submanifold with `T_y M_alpha=ker I(y)`,” or a constant-rank neighborhood hypothesis, as an additional premise. Either strengthened reading excludes the stress test. The source pages inspected do not explicitly display such an extra neighborhood-rank clause within A–E, but this audit has not resolved the correct authorial or published-version interpretation. A subject expert should verify the source wording and all relevant context before treating it as a defect. In particular, do **not** state that the 2002 publication is incorrect based on this report and example.

For QTDS, this stress test is not a counterexample to its stated admissible profile class: its nonzero roots are required to be simple. Its value here is to prevent silently treating “rank constant on the fibre” as a substitute for the report's used manifold/normal-bundle geometry in an attempted implication.

## Reviewable next step

Ask an independent reader to check (i) whether the 2002 published theorem includes a stronger geometric hypothesis, (ii) whether the displayed RR-3675 A–E have an additional convention not captured above, and (iii) whether a correct compact, constant-rank pathwise zero-observation local theorem plus explicit tail/error estimates subsumes any QTDS selection or normal-law statement. Do not resolve missing published text or potential theorem implications by relying on a keyword match or this internal note alone.
