# O2 stratified normal-tube asymptotic bridge

Status: a handwritten local theorem with an explicit proof route. It uses the
standard finite-dimensional change-of-variables theorem, not an unformalized
``coarea oracle``. It is not yet the countable global P1 theorem.

## Correct rank-​`r` local statement

Let (Ssubset F^{-1}(y)) be one (C^3) clean stratum of codimension
(r), where `rank DF(s)=r` on (S). Set


[
N_s=(T_sS)^⊥=(\ker DF(s))^⊥,qquad
A_s=DF(s)|_{N_s}:N_s\longrightarrow\mathbb R^m,
]

and (J_s=sqrt{det(A_s^*A_s)}>0).  On a relatively compact chart cell
(Csubset S), choose a smooth orthonormal normal frame and its tubular map
(Phi(s,v)), with (Phi(s,0)=s) and normal-coordinate volume density
(j_Phi(s,0)=1) relative to (mathcal H^{d-r}|_S,dv). Assume the actual
Taylor remainder obeys


[
F(Phi(s,v))-y=A_sv+R_s(v),qquad |R_s(v)|le L_C|v|^2.
]

For a continuous prior density (pi), define


[
I_epsilon(C)=\int_{Phi(C\times B_{\rho_C})}
 \pi(x)(2\pi\epsilon^2)^{-m/2}
 e^{-|F(x)-y|^2/(2\epsilon^2)}\,dx .
]

Then, after shrinking the physical tube once so that its quadratic remainder
is controlled,


[
\boxed{\quad
 \epsilon^{m-r} I_epsilon(C)\longrightarrow
 (2\pi)^{(r-m)/2}\int_C\frac{\pi(s)}{J_s}
 \,d\mathcal H^{d-r}(s).
\quad} \tag{L}
]

This is the coefficient used by P1. It is neither
(sqrt{det(DFDF^*)}) (zero when (r<m)) nor an ambient square-chart
determinant.

## Proof and coefficient audit

At fixed (s), choose orthonormal coordinates of (N_s) and of
({\rm range}(A_s)).  The singular-value decomposition makes
(A_s\) diagonal with positive values (sigma_1,ldots,sigma_r).  Make the
anisotropic change of variables


[
w=A_sv/\epsilon,qquad dv=\epsilon^r J_s^{-1},dw.
]

The likelihood prefactor contributes
((2\pi)^{-m/2}\epsilon^{-m}); the normal change of variables contributes
(\epsilon^r/J_s); and


[
\int_{\mathbb R^r}e^{-|w|^2/2},dw=(2\pi)^{r/2}.
]

Their product is exactly
((2\pi)^{(r-m)/2}\epsilon^{r-m}/J_s).  Since
(v=\epsilon A_s^+w), the quadratic term satisfies


[
\frac{|R_s(v)|}{\epsilon}
 \le L_C\epsilon\,|w|^2/a_C^2\to0,
]

where `a_C>0` is any certified uniform lower normal scale on the cell (the
infimum of the smallest singular values is one canonical choice). The tube
Jacobian and prior converge to (1) and (pi(s)), respectively, only
because the normal chart is required to be Hausdorff-normalized at zero
normal coordinate. On a compact cell they
are uniformly bounded, while the once-shrunk tube yields a Gaussian envelope
in (w). Dominated convergence and Fubini prove (L).

The argument also explains the two scale fields which must not be conflated:
the physical quadratic window is controlled by (a/(L+1)), whereas the
anisotropically rescaled remainder contains (L/a^2). The latter is harmless
for one compact cell but must be recorded in any noncompact uniformization.

## From local cells to a countable theorem

The Borel Gram--Schmidt construction supplies measurable ambient normal
vectors, but it is not used as a differentiable tubular frame. Instead, on
each fixed-rank stratum, split into finitely many nonzero derivative-minor
patterns; each pattern has a smooth local normal frame and IFT chart. Second
countability then gives a countable cover. Measurable least-index allocation
removes overlaps before summing; this is the role already formalized by the
actual-atlas modules.

For a noncompact chart, a usable *geometric* distortion field must be made
explicit. With (\rho_{\rm eff}(s)=
\min(\rho(s),a(s)/(2(L(s)+1)))), define the actual local distortion


[
D(s)=\sup_{|v|\le\rho_{\rm eff}(s)}
 \frac{\pi(\Phi(s,v))j_\Phi(s,v)}{\pi(s)}.
]

The proof uses the safe field (D^\sharp(s)=\max(1,D(s))), unless the
Hausdorff-normal chart normalization proves (D(s)\ge1) directly. It needs
(D(s)<\infty) chartwise and a single displayed complexity
integral controlling


[
\frac{\pi(s)}{J_s},o(s)D^\sharp(s)
\left[1+\rho_{\rm eff}(s)^{-q}+
 \left(\frac{L(s)+1}{a(s)}\right)^q+
 \left(\frac{L(s)+1}{a(s)^2}\right)^q\right]. \tag{G}
]

The last term is the rescaled-remainder bookkeeping above. It is not a
branchwise summable envelope: (D,​\rho,​a,​L,​o) are all local quantities
computed from (F,​S,​\Phi,​\pi), and finiteness of the one integral is the
actual theorem hypothesis. Under (G), the physical-coordinate Gaussian
bound integrates to the true (1/J_s) factor, yielding a dominated tail for
the allocated countable atlas. A literal low-sublevel cover then gives the
near-level complement bound by the existing energy-gap argument.

## What remains before O2 can close

1. Replace the informal “same measurable control field” wording in the P1
   target by the explicit (D)- and (a^{-2}L)-cost, and verify it from
   actual geometry for the radial witness.
2. Formalize the finite pivot-pattern / countable IFT atlas and the chartwise
   normal-coordinate COV statement. The external Federer/Simon coarea result
   may certify the full-rank local submersion steps, but cannot supply the
   variable-rank mixture or noncompact tail.
3. Prove that (G), not an assumed `Summable` sequence, supplies the common
   envelope and the complement decay for the stated general class.

Until these are completed, (L) is a rigorous local bridge and the mixed
polynomial result is a complete witness-level law, but P1 remains unproved.
