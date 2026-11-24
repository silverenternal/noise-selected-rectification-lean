# R4 branch-adapted Hölder selected-contact error blueprint

Date: 2026-09-24

For a real function `ρ`, physical scale `δ >= 0`, scaled contacts `0,l`, and
selected scaled contact `nearestContact l y`, set

```text
q(y) = ρ (δ * nearestContact l y).
```

Assume the global pointwise Hölder interface

```text
|ρ x - ρ z| <= A * |x-z|^α
```

for every real `x,z`.  Instantiate it only at `δ*y` and the selected physical
contact `δ*nearestContact l y`.  The existing exact geometry identity turns
the separation into `δ * twoContactDistance l y`; nonnegative real-power
multiplication then gives the target factor
`A * δ^α * twoContactDistance l y^α`.

This is a pointwise producer for a later selected-contact comparison.  It
must not integrate, divide by a mass, define a probability law, claim TV or
an asymptotic result, or identify any manuscript display.
