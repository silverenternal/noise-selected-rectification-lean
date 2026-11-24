# R7 normalizer–truncated-Mellin gap: convergence interface

**Status:** bounded-gap theorem checked; convergence is not established.

For a literal critical root `T ≥ 1`, the checked theorem
`critical_normalizer_sub_truncatedMellin_mem_Icc` proves

\[
-2 \le K_{L,1/2}-M(T)\le4,
\qquad
M(T)=\int_{(0,T]}t^{-1/2}(1+t)^{-1/2}\,dt.
\]

The exact intended split is `K - M(T) = tailActual(T) - headDeficit(T)`.
Current checked atoms give only `0 ≤ headDeficit(T) ≤ 2` and
`0 ≤ tailActual(T) ≤ 4`. Boundedness of these two terms does not imply either
term converges, nor that their difference converges.

A later convergence theorem needs at least one checked interface:

1. `tailActual(T_n) → 0` along selected roots; and
2. convergence (or a Cauchy/tail representation) of `headDeficit(T_n)`.

Neither is supplied by the present fixed-root tail majorant or finite-head
primitive comparison. No gap limit or constant is claimed.


## Tail half status update (2026-09-18)

`R7CriticalTailDecayAtom.lean` now proves the selected-root estimate
`tailActual(T) ≤ 4/T` and `tailActual(T_n) → 0` at natural cutoffs. Thus
interface item (1) is closed by kernel-checked evidence. The remaining blocker
is item (2): convergence or a Cauchy/tail representation for the moving
head deficit. Consequently no limit for `K-M` or second-order actual-normalizer
constant is promoted.

## Sharpened one-sided gap (2026-09-18)

The same file now also proves
`critical_normalizer_sub_truncatedMellin_le_four_div`: for every literal root
`T ≥ 1`,

\[
 K_{L,1/2}-M(T)\le 4/T.
\]

This uses the exact head-plus-tail decomposition, nonnegativity of the head
deficit, and the checked tail estimate.  Along a selected natural-root
sequence it yields the eventual quantitative bound
`K(n,1/2)-M(T_n) ≤ 2/n` via `eventually_selected_normalizer_sub_truncatedMellin_le_two_div_nat`.
Thus the gap has a certified one-sided limsup bound (`≤ 0`); the lower side
still depends on the moving head deficit, for which no convergence/Cauchy
representation is currently available.  No two-sided gap limit or additive
constant is promoted.
