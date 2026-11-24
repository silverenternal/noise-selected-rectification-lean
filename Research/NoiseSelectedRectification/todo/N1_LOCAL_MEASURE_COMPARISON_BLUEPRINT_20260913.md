# N1 fixed-domain local-to-global measure comparison

This records the proof architecture of `P2LocalMeasureComparison.lean`.
The initial attempted file-creation batch failed before writing the intended
blueprint; this file was recovered during validation, so it is not evidence
of a successful pre-code blueprint write.

Given arbitrary measures μ ν, a measurable S, and a measurable countable
cover U_n of S, suppose every measurable B⊆U_n satisfies μ(B)≤c ν(B).
Construct V_n=U_n\⋃j<n U_j and B_n=S∩V_n. These are measurable and pairwise
disjoint. The least index of a cover containing each point proves ⋃B_n=S.
Countable additivity, ENNReal sum monotonicity, and multiplication through
tsum yield μ(S)≤c ν(S), including c or either measure taking value infinity.

This addresses only gluing once local comparisons on all measurable
subcells are established for two fixed measures. Applying it to area requires
continuous-J integration comparisons, Borel image measurability, a genuine
image pullback measure for the injective chart, and a topological countable
cover. No such input is assumed silently or promoted to a theorem here.
