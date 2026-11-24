# N1 affine coefficient-direction semantic audit (2026-09-24)

Status: **passed_scoped; directional obstruction, replacement, and kernel
replay checked.**

## Exact scalar classification

Let `a,c : ℝ≥0∞`.

| Area case | Meaning of `a ≤ c*a` |
| --- | --- |
| `0 < a < ∞` | exactly `1 ≤ c` |
| `a = 0` | always true |
| `a = ∞` | exactly `c ≠ 0` |

Consequently, on every positive finite cross-image the concrete unweighted
base-area premise required by the current explicit local-mass theorem is
equivalent to `1 ≤ c p.1`.

## Actual continuous-floor producer audit

`exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation` exports
only:

```text
0 < c i
c i ≤ ofReal(intrinsicDensity z)  on floorDomain i.
```

Neither statement implies `1 ≤ c i`.  The typed constants `c=1/2` and
`density=1` already refute that logical inference.

The underlying local-floor proof constructs

```text
ofReal ((gaussianWeight x / normalGram x) / 2).
```

For the affine sheet, `normalGram x = 1` and `gaussianWeight x ≤ 1`, so this
constructive coefficient is strictly below one at every point.  It remains a
valid pointwise coefficient below the actual closed-grid intrinsic density.
The outer existential/choice packaging does not expose definitional equality
between its selected `c` and this named coefficient, so the audit does not
claim such equality; it proves that the genuine affine floor construction
class supplies no `1 ≤ c` principle.

## Valid replacement and literal objects

The replacement theorem keeps:

- the exact pair `p`;
- the exact `pairDisjointifiedTangentBase`;
- the same `affineJointImage ... p`;
- Lebesgue volume on the real tangent coordinate; and
- the actual caller-supplied `baseWeight`.

From `baseWeight t ≤ c p.1` on that same base, set-integral monotonicity and
the exact base-area identity give

```text
∫⁻ baseWeight ≤ c p.1 * H¹(affineJointImage ... p).
```

This is the coefficient mechanism already used conceptually by the local
same-cross-image normal-tube theorem.  It does not insert `c` into an
unweighted set measure.

## Remaining producer

For the explicit all-pair route, one must prove a same-cell tangent factor
`baseWeight_p ≤ c p.1`, or a uniform multiple of that inequality which is
absorbed into the normal constant.  The current explicit local-mass theorem
uses unweighted base volume, so it cannot consume arbitrary positive floor
coefficients without this redesign.
