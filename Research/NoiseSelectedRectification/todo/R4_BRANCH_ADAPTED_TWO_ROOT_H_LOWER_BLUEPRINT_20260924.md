# R4 two-root normalizer lower-bound blueprint

Date: 2026-09-24

For `0 < m`, `0 < n`, and `2 <= L`, retain the literal kernel
`h m n L y = exp (-(y^(2m) * (y-L)^(2n))/2)`.  The already certified left
and right root windows are disjoint.  Their restricted lower bounds can be
reassembled under the same Lebesgue measure and compared with the full
normalizer `H m n L = integral h m n L`.

The target is exactly `E_n * (2*r_L) + E_m * (2*r_R) <= H m n L`, where
`E_n = exp (-(3/2)^(2n)/2)`, `r_L = L^(-n/m)`, and `r_R = L^(-m/n)`.

This is a fixed-`L` lower bound only: no weighted moment, asymptotic ratio,
display (13)/(14), probability, or priority conclusion is in scope.
