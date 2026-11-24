# Semantic audit: normalized intrinsic cylinder budget

- **Same physical chart:** yes; all events use `affineExplicitProductChart qPhysical`.
- **Same centre:** yes; it is carried by the single literal `qPhysical` value.
- **Same weight:** yes; normalization and the cylinder estimate both use
  `affineExplicitFibrewisePhysicalWeight qPhysical`.
- **Same cylinder:** yes; pair-union equality is used in the reverse direction
  to rewrite the exact `Icc (-R) R × univ` preimage.
- **Same pair family:** yes; finite heads are subsets of the exact pair family
  occurring in the coefficient-free closure.
- **Same intrinsic charge:** yes; no surrogate density or alternative fibre is
  introduced.
- **Normalizer:** exact `ENNReal.ofReal Real.pi`, already proved positive and
  finite.
- **Live selected density:** absent. No posterior identification is claimed.

Status before serial Lean replay: **implemented, pending typecheck**.
