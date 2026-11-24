# Independent audit: R4 negative separated coalescing expansion

Date: 2026-09-15

Status: **passed for the displayed scalar reflection extension and its current
source integration.** This audit supplies no priority, originality, Q2, or
submission conclusion.

## Independent mathematical check

For `s>0`, direct substitution in the defining Lebesgue integral, including
the reversal of endpoints, gives

```text
E_(epsilon,-s)^rho(R)
= integral_R rho(-z) exp(-z^(2m)(z-s)^(2n)/(2 epsilon^2)) dz
= E_(epsilon,s)^(rho_tilde)(R),
rho_tilde(z) = rho(-z).
```

The even powers are essential: `(-z)^(2m)=z^(2m)` and
`(-z+s)^(2n)=(z-s)^(2n)`. The reflected prior is bounded, continuous, and
nonnegative, with `rho_tilde(0)=rho(0)>0`, so every hypothesis of the
already audited positive separated theorem applies when
`s/epsilon^(1/(m+n)) -> infinity`.

That theorem yields exactly

```text
rho(0) C_m epsilon^(1/m) s^(-n/m)
+ rho_tilde(s) C_n epsilon^(1/n) s^(-m/n)
+ o(epsilon^(1/m) s^(-n/m) + epsilon^(1/n) s^(-m/n)).
```

Replacing `s` by `|tau|=-tau` gives the current theorem. In particular,
`rho_tilde(s)=rho(-s)=rho(tau)`, so the second coefficient in the manuscript
is correct. The audit rejects `rho(|tau|)` for a nonsymmetric prior, and
confirms that no interchange of `m,n` or of `C_m,C_n` occurs under this
reflection.

## Source and rendering audit

The source at `main.tex:317` states exactly the checked negative path and
uses the positive theorem by label. A fresh standard-directory two-pass
replay ran:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
rg -n -i 'undefined|LaTeX Warning|Citation.*undefined|Reference.*undefined|Overfull|Underfull|^!|Error' main.log
pdfinfo main.pdf
pdffonts main.pdf
```

Both passes succeeded. The diagnostic scan's only `Error` match is TeX's
`infwarerr` package name. `pdfinfo` reports five A4 pages and no encryption;
every listed font is embedded. `pdftotext` of pages 4--5 shows the theorem,
its complete proof, and the scope boundary in reading order without a broken
reference or omitted formula.

## Disposition

The reflection extension is faithfully integrated at the stated scalar
scope. It remains a consequence of the positive T3 theorem, not a new
general coalescence theorem. R4 remains `priority_unverified`; direct
comparator sufficiency, verified Q2 fit, author/publisher assembly, and the
final release gates remain open.
