# QTDS selection theorem: focused mathematical review, 2026-11-24

**Reviewed artifact:** frozen `outputs/QTDS_Submission_Package/upload-candidate/main.tex`, especially lines 125–132, 706–825 and 1350–1755 (line numbers identify this snapshot). This is a model-assisted mathematical check, not independent human review, a formal proof replay, or a prior-art assessment.

**Conclusion within scope:** The displayed assumptions support the main weak/BL selection theorem, the denominator limit, the isolated-cell `O(ε)` posterior bound and the normal-coordinate law. I found no substantive gap in the reviewed geometry or selection proof. Two small clarifications are suggested for the separately claimed uniform-tightness statement and an omitted `ε≤1` convenience bound; they do not affect the weak-limit proof.

## Checks

1. **Literal allocation and exterior gap.** The zero set is closed (continuity) and uniformly separated; hence it is countable and locally finite. Because `ρ<d/4`, the root rectangles are pairwise disjoint; because `ρ≤1/4`, they are disjoint from `S_ρ=R×(−ρ,ρ)` and from `T={|y|≤1/2}`. Outside `S_ρ` and the rectangles, if `|y−1|≥ρ` then both `|y|≥ρ` and `|y−1|≥ρ`, giving `|y(y−1)|²≥ρ⁴`. Otherwise `|y−1|<ρ`, and the point's exclusion from every open rectangle gives `|x−z|≥ρ` for each root; the exterior hypothesis gives `|g(x)|≥η` and so `|yg(x)|²≥(1−ρ)²η²`. Thus `e_ρ=min(ρ⁴,(1−ρ)²η²)>0` is valid. Since `Tᶜ⊂S_ρᶜ`, the same bound applies to the required `Tᶜ` physical complement. Multiplying by the normalized Gaussian prior and integrating gives at most `exp(−e_ρ/(2ε²))`.

2. **Gaussian packing and isolated cells.** Every unit interval has at most `ceil(1/d)+1` roots; the manuscript's comparison with `exp(−((|k|−1)_+)²/4)` is summable and its overlapping endpoint convention is harmless for an upper bound. For `x=z+u`, `y=1+v`, `|u|,|v|<ρ`, the energy is `(1+v)²(g(z+u)²+v²)≥a(u²+v²)` with `a=(1−ρ)² min(c²,1)>0`. The inequality `(z+u)²≥z²/2−u²`, together with `|u|≤ρ`, bounds the prior by `(2π)⁻¹ exp(−z²/4) exp(ρ²/2)`. Extending the residual Gaussian integral to R² gives precisely `∫_{I_z}p_ε≤(exp(ρ²/2)/a)exp(−z²/4)ε²`. Summing via packing yields `O(ε²)`. Neither a bound on `g'` away from roots nor a supplied atlas majorant is used.

3. **Sheet and denominator.** In `T`, `y=εu` and zero extension outside the moving domain yield an integrable `C exp(−x²/2−u²/8)` majorant for every bounded test. Pointwise dominated convergence produces the normal integral `sqrt(2π)/sqrt(1+g(x)²)`. Thus the coefficient is exactly

   `A_g=(2π)^(−1/2) ∫ exp(−x²/2)/sqrt(1+g(x)²) dx`,

   which is strictly positive and finite. The non-sheet root and physical-complement estimates are `O(ε²)+o(ε)`, so `Z_ε/ε→A_g`. It is legitimate to divide test numerator limits by this nonzero limit. The limiting probability is the manuscript's `Q_g⁻¹ exp(−x²/2)/sqrt(1+g(x)²) dx` on `y=0`. A weak limit on R² implies convergence for bounded-Lipschitz test metrics.

4. **Normal law.** With bounded continuous `Φ(x,u)`, the same dominating function applies to `Φ(x,y/ε)` in the sheet; the total contribution outside `T` divided by ε vanishes. Dividing by `A_g` gives `(2πA_g)⁻¹ exp(−x²/2−(1+g(x)²)u²/2)`. Its integral equals one by the preceding normalization. The conditional-on-basin assertion follows because the selected sheet belongs to the open basin and its limiting probability is one; bounding the change in expectations by the omitted mass establishes the result.

## Editorial/rigour clarifications

- The proof of compact containment at lines 1716–1740 explicitly constructs, for each `δ`, an `ε_δ` and a compact `K_δ` valid for all `ε≤ε_δ`. That establishes asymptotic tightness. The earlier proposition's stronger wording asserts uniform tightness of the whole interval `(0,ε0]` for a fixed sufficiently small `ε0`; to show this directly, handle `[ε_δ,ε0]` as well. Since `Z_ε` is nondecreasing in ε and strictly positive, for `ε≥ε_δ` the probability density is bounded by the Gaussian prior divided by `Z_{ε_δ}`; a sufficiently large compact rectangle therefore makes that subfamily tight. Union this rectangle with `K_δ`. This is a short repair of exposition, not a counterexample or an obstruction to weak convergence.
- In the compact-containment proof, the root tail after normalization is `(2C_g/A_g) B_g(N) ε`. The text bounds it by `(2C_g/A_g)B_g(N)` without explicitly stating the needed harmless restriction `ε≤1`. Include `ε_δ≤1` or retain the factor of ε when choosing the tail.
- The focused analysis does not check the full manuscript's dynamics, time-interpolation estimates, bibliography, author claims, numerical figure, Lean supplement, or TeX compilation. These require separate checks.
