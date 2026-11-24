# Periodic-sheet reciprocal Gram evidence

`P2PeriodicSheetReciprocalGram.lean` proves
`continuous_periodicSheet_reciprocal_normalGram`: along the actual periodic
sheet parameter s, the skeleton's live normalGram equals
`sqrt (1 + sin (πs)^2)`, and its reciprocal is continuous on all ℝ.

Final check: `lake env lean Research/NoiseSelectedRectification/P2PeriodicSheetReciprocalGram.lean`, terminal exit 0; axioms exactly propext, Classical.choice, Quot.sound. SHA-256:
`160b96691ad39566376695753b27634c3c46f2fb343b8357440c78f69a75ea32`.
This is a witness-specific supporting atom. It does not instantiate arbitrary
NSR-S rank-selected varying normal spaces or prove a general data.normalGram
continuity theorem.
