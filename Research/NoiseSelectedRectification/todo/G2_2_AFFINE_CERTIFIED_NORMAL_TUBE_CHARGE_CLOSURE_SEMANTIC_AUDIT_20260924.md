# G2-2 affine certified normal-tube charge closure — semantic audit (2026-09-24)

## Literal-object audit

The new theorem
`lintegral_cell_le_normalConstant_mul_sameCanonical_sliceCharge_of_areaCertificate`
uses the following objects without replacement:

| Object | normal-tube side | area/charge side | Result |
| --- | --- | --- | --- |
| allocation | `A` through its centre | `A` | identical |
| physical cell | `cell` | `cell` | identical |
| allocation label | centre indexed by `i` | footprint indexed by `i` | identical |
| canonical child | final charge at `k` | certificate `(i,k)` | identical |
| base footprint | selected derivative-kernel footprint at the anchored centre | `affineBaseFootprint A cell i` | definitionally identical |
| coefficient | base weight bounded by `coeff i` | floor and charge use `coeff i` | identical |
| nonescape/fibre witness | `hnonescape`, `hne` | `hnonescape`, `hne` | identical |

`affineAnchoredStratumCenter` changes only the proof-carrying subtype.  Its
ambient value is definitionally `A.allocation.anchored.center i`; no new point
or equality assumption is introduced.

## Proof-direction audit

The proof first invokes the existing frozen-Haar normal-tube theorem.  Its
only unresolved final premise is the base-footprint integral bounded by the
same child charge.  The existing area-certificate consumer proves exactly
that premise from `hfloor`, `hweight`, and `areaCertificate`.  There is no
reversal of a containment or measure inequality and no division by a possibly
zero coefficient.

## Adversarial checks

- The theorem still asks for the physical-to-coordinate integral equality;
  it does not infer it from measure calibration.
- It still asks for `IsCylindricalNormalDomain`; Borelness is not treated as
  product saturation.
- It still asks for a pointwise envelope on the exact cylinder.
- It still asks for a normal integral bound.
- It cannot silently use a certificate for another child because `k` occurs
  in both `AffineSameCrossImageAreaCertificate ... i k` and the concluding
  `sliceCharge ... k`.

## Status

`passed_scoped`.  This reduces the earliest affine normal-tube caller from
five analytic/geometric producers to four by eliminating the separate
base-charge producer.  Physical posterior transport and general G2 remain
open.

