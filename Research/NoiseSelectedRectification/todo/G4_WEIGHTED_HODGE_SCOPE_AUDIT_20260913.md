# G4 weighted Hodge stationarity scope audit

`lake env lean Research/NoiseSelectedRectification/WeightedHodgeStationarity.lean`
exits 0. The four declarations printed by the module use only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

The results prove Hilbert-space orthogonality/annihilation certificates and a
local constraint derivative identity. They do not construct the NSR posterior
velocity, identify a global weak PDE source, or prove OU endpoint convergence;
they are therefore supporting evidence only for blocked G4.
