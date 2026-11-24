# R4 branch-adapted canonical-law evidence

Date: 2026-09-15

Status: **proved as a scalar analytic atom; not independently audited; not
integrated; priority_unverified.**

This is a finite strengthening of the global moving-parameter canonical-law
bound in the R4 manuscript. That theorem compares every scaled point to
rho(0), so its error necessarily includes the physical contact separation
abs(tau)^alpha. The result here compares each scaled point to the prior
value at its nearest contact. It removes that term and gives a uniform
O(delta^alpha) bound, including fixed sufficiently small nonzero tau. It
concerns only the literal scalar kernel below; it makes no normal-form,
multidimensional, priority, novelty, Q2, or submission claim.

## Literal setting and theorem

Fix positive integers m,n, set p=m+n, and write

    h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
    H(lambda)   = integral_R h_lambda(y) dy,
    d_lambda(y) = min(abs(y), abs(y-lambda)),
    delta       = epsilon^(1/p).

Let rho:R->[0,infinity) be bounded, with rho(0)>0, and globally
alpha-Holder for some 0<alpha<=1:

    abs(rho(x)-rho(z)) <= A_alpha abs(x-z)^alpha.               (H)

For tau=delta lambda, define the contact-adapted weight

    q_(tau,lambda)(y)
      = rho(0)    when abs(y) <= abs(y-lambda),
      = rho(tau)  when abs(y) >  abs(y-lambda),

where the tie convention is immaterial. Let Q_(epsilon,tau) be the
probability law on the scaled coordinate y=x/delta with density

    q_(tau,lambda)(y) h_lambda(y) /
    integral_R q_(tau,lambda)(u) h_lambda(u) du.                (Q)

There is a finite constant D_(m,n,alpha), depending only on the displayed
indices, such that

    integral_R d_lambda(y)^alpha h_lambda(y) dy
    <= D_(m,n,alpha) H(lambda)                    for all lambda in R. (CM)

Put

    r_star = (rho(0)/(2 A_alpha))^(1/alpha)

when A_alpha>0; if A_alpha=0, take r_star=infinity. For every
abs(tau)<=r_star,

    abs(E_(epsilon,tau)(R)/
        (delta integral_R q_(tau,lambda)h_lambda) - 1)
    <= eta_epsilon,

    d_TV(P_(epsilon,lambda), Q_(epsilon,tau))
    <= eta_epsilon/(1-eta_epsilon)                              (BA)

whenever eta_epsilon<1, where

    eta_epsilon = 2 A_alpha D_(m,n,alpha) delta^alpha/rho(0).

Here P_(epsilon,lambda) is the actual normalized law of X/delta. Thus the
branch-adapted law has a uniform O(delta^alpha) evidence and TV remainder
over all lambda=tau/delta with abs(tau)<=r_star. This includes the separated
regime with a fixed nonzero tau in that neighborhood. It does not say that
the single-weight law Pi_lambda of the manuscript remains correct there.

## Proof of the contact-relative moment bound

Simultaneous reflection (y,lambda)->(-y,-lambda) preserves h, H, and d, so
take lambda=L>=0.

For 0<=L<=2, the compact envelope

    g(y) = 1_{abs(y)<4} + exp(-2^(-2n-1) abs(y)^(2p))

dominates h_L, while the calculation in the existing global-moment record
gives H(L)>=b_(m,n)>0. Since d_L(y)<=abs(y),

    integral d_L(y)^alpha h_L(y)dy
    <= integral abs(y)^alpha g(y)dy
    <= [integral abs(y)^alpha g(y)dy / b_(m,n)] H(L).          (1)

Now let L>=2, and split at the midpoint L/2. On y<=L/2,
d_L(y)<=abs(y) and abs(y-L)>=L/2; therefore

    integral_(y<=L/2) d_L(y)^alpha h_L(y)dy
    <= C_(m,n,alpha) L^(-n(alpha+1)/m),                        (2)

by the substitution u=L^(n/m)y, where

    C_(m,n,alpha)
    = integral_R abs(u)^alpha exp(-2^(-2n-1)abs(u)^(2m))du < infinity.

On y>=L/2, put t=y-L. Then d_L(y)<=abs(t) and abs(y)>=L/2, giving

    integral_(y>=L/2) d_L(y)^alpha h_L(y)dy
    <= C_(n,m,alpha) L^(-m(alpha+1)/n).                        (3)

The two root intervals abs(y)<=L^(-n/m) and
abs(y-L)<=L^(-m/n) are disjoint. On them respectively,

    y^(2m) abs(y-L)^(2n) <= (3/2)^(2n),
    y^(2m) abs(y-L)^(2n) <= (3/2)^(2m).

Hence, with a_r=exp(-(3/2)^(2r)/2),

    H(L) >= 2 a_n L^(-n/m) + 2 a_m L^(-m/n).                   (4)

Divide (2) by the first term in (4), and (3) by the second. Since
L^(-n alpha/m)<=1 and L^(-m alpha/n)<=1, respectively,

    integral d_L^alpha h_L / H(L)
    <= C_(m,n,alpha)/(2a_n) + C_(n,m,alpha)/(2a_m).            (5)

Together with (1), this proves (CM), for example with D equal to the
maximum of the constants in (1) and (5).

## Evidence and total variation

The exact rescaling is

    E_(epsilon,tau)(R)
    = delta integral_R rho(delta y)h_lambda(y)dy.

At every y, the definition of the Voronoi weight selects c(y) in {0,tau}
with abs(delta*y-c(y))=delta*d_lambda(y). Thus (H) and (CM) yield

    ||rho(delta .)h_lambda-q_(tau,lambda)h_lambda||_1
    <= A_alpha delta^alpha D_(m,n,alpha) H(lambda).            (6)

For abs(tau)<=r_star, Holder continuity also gives rho(tau)>=rho(0)/2.
Therefore the target normalizer

    C = integral q_(tau,lambda)h_lambda

satisfies C>=rho(0)H(lambda)/2, and (6) is at most eta_epsilon C. This
proves the first line of (BA). If A is the actual scaled normalizer, then
A>=C-||F-G||_1>=(1-eta_epsilon)C. The elementary normalized-density
inequality

    d_TV(F/A,G/C) <= ||F-G||_1/A

now proves the second line of (BA).

## Boundary checks

* The lower bound rho(tau)>=rho(0)/2 is needed for a uniform relative
  statement. A nonnegative Holder prior can vanish at a distant second
  contact, making the contact-weighted target normalizer unsuitable for the
  stated denominator floor.
* This theorem does not contradict the fixed-tau obstruction for the old
  canonical law: for a nonconstant prior, rho(tau) is deliberately retained
  in (Q), rather than replaced by rho(0).
* If rho is constant, q=rho(0) and the comparison is exact. This checks
  consistency with the original canonical profile.

## Required next gate

An independent audit must check the midpoint partition, both root lower
bounds in (4), the m,n interchange in (3), and the factor two in
eta_epsilon. Until that audit and a separate manuscript-integration
decision, this remains an unintegrated scalar atom.
