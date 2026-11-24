# R4 two-contact exterior gap evidence

`exterior_two_contact_energy_gap` proves that outside the two fixed cutoffs
`[-1/3,1/3]` and `[2/3,4/3]`, the squared observation energy is at least
`1/531441`. The proof splits the complement into the left, middle, and right
intervals and bounds both polynomial factors explicitly.

Consequently the pointwise likelihood on this exterior is at most
`exp(-1/(2*531441*epsilon^2))`. This is the required genuine energy-gap input
for a Gaussian-prior exterior integral; the subsequent density integration is
not yet promoted to a posterior selection result.
