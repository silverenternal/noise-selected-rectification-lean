# Periodic full canonical certificate equivariance (2026-09-27)

Status: `in_progress`; no unconditional uniform-grid certificate or canonical nonescape witness is asserted.

## Exact objective and predecessor edge

For the literal periodic skeleton, seek one `N : ℕ` satisfying

```lean
∀ s : ℝ, IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
  periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
  ⟨pairToPlane (s,0), sheet_membership⟩ N
```

and one corresponding uniform certificate for every isolated root. The predecessor is the full 11-component `IsCanonicalOwnedCOVCell` in `P2NSRSCanonicalCellCover.lean`, not the five-component explicit affine-grid certificate in `P2NSRSPeriodicSheetExplicitGridCOV.lean`. The preceding localization result is `N2PeriodicCanonicalNonescapeProducer20260927.lean`.

## Atomic transport route

1. Check exact 2-periodicity of the literal F and derivative at every physical point; in the isolated family, use the already checked integer source/output sign conjugacy. This establishes formula-level symmetry only.
2. For the sheet, show the frozen derivative-range projection and kernel product coordinate transport under `s → s+2k`, including the canonical derivative-inverse ambientization. The relevant raw coordinate equality should hold pointwise.
3. Prove that the **selected** `rankSelectedOrthogonalProductChart` at translated centres has the needed source transport on one fixed ball. The chart's source comes from `orthogonalSubmersionLocalProductChart`, ultimately strict IFT; raw coordinate equality does not identify the selected source. A germ equality must be upgraded to one radius independent of k. This is the first exact gap in the complete COV predicate.
4. Transport the other full predicate fields on that ball: injectivity, measurability, derivative, positive determinant lower bound, determinant oscillation `< 1`, slice recognition, and literal owner. A fixed numeric Jacobian lower bound and radius then give one grid index N by reciprocal refinement.
5. For isolated roots, perform the same source-radius upgrade through the checked output-sign and dependent `WithLp` coordinate conjugacy. `P2NSRSPeriodicIsolatedLocalInverseTransport.lean` currently proves only `∀ n, ∀ᶠ q near base`, whose neighborhood may depend on n. The dependent coordinate equivalence must also carry metric balls uniformly.

## Falsification and promotion gate

A family of local partial homeomorphisms can have the same pointwise coordinate formula and equal germs while its selected source balls shrink with the centre. Therefore formula periodicity plus local openness does not by itself prove source equivariance or one grid index. An exact full-predicate transport theorem, or a direct quantitative IFT theorem giving a chosen-source lower radius, must close this gap. A theorem conditional on source transport cannot be promoted to an unconditional witness. Focused Lean replay and `#print axioms` are required before any status upgrade.

## Checked atom and boundary audit

`N2PeriodicFullCertificateEquivariance20260927.lean` now proves exact two-periodicity of the nonlinear pair map, its derivative, its energy, and the corresponding **actual Euclidean Plane** forward map and Fréchet derivative. Thus formula-level and derivative-level sheet symmetry are checked F-side facts.

The same Lean file projects complete sheet and isolated-root reciprocal-grid certificates to their strict-IFT source-ball inclusions. This field is not present in the explicit affine-grid certificate. A separate checked countermodel uses open balls centred at `2n` with radii `1/(n+1)`: every translated centre belongs to its source, while no fixed positive radius fits all sources. The countermodel concerns the logical step from local sources and periodic coordinate formulas to a common radius; it does **not** show that the repository's particular chosen canonical source shrinks.

The actual `rankSelectedOrthogonalProductChart` is built in `P1CleanStratumLocalGeometry.lean` via `orthogonalSubmersionLocalProductChart`; that object is `orthogonalSubmersionData ... .toOpenPartialHomeomorph` in `P1OrthogonalSubmersionProductChart.lean`. Its first and second coordinate formulas are exact, but its `source` is selected by the strict-IFT construction. No checked theorem equates or uniformly sandwiches those sources after the sheet two-shift. To complete the full-predicate transport, the smallest next interface is a single positive radius `r` for which every shifted sheet-centre ball lies in its **selected** source; then uniform derivative/owner bounds must be checked on that same ball. A source-transport theorem from one compact period is another sufficient interface.

For isolated roots, the existing root conjugacy provides exact F and derivative transport after output reflection, while `P2NSRSPeriodicIsolatedLocalInverseTransport.lean` provides only eventual inverse equality separately for each integer root. The same source-ball and dependent-coordinate metric transport gate remains. Neither the sheet nor isolated full grid certificate is upgraded to unconditional status.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicFullCertificateEquivariance20260927.lean` exits 0. All ten printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
