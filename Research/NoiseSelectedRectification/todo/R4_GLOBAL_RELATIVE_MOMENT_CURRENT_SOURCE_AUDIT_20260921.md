# Current-source adversarial audit: R4 global relative-moment theorem

Date: 2026-09-21

Status: **passed for the stated literal scalar theorem; no parent-gate or priority change.**

This fresh audit rederives the global relative-moment claim in R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md and current theorem global-canonical-law in manuscript/r4_coalescing_contact/main.tex. It checks asymmetric orders, both outer half-lines, the root-zero lower bound, and the total-variation normalization constant.

## Independent calculation

For positive integers m,n, set p=m+n and h_lambda(y)=exp(-y^(2m)(y-lambda)^(2n)/2). The identity h_(-lambda)(-y)=h_lambda(y) preserves H(lambda)=integral h_lambda and M_alpha(lambda)=integral |y|^alpha h_lambda without exchanging m,n. Hence take lambda=L>=0.

For 0<=L<=2, h_L<=1 on |y|<4 and h_L(y)<=exp(-2^(-2n-1)|y|^(2p)) outside that interval. This gives an integrable common alpha-moment envelope. Since |y-L|<=3 on |y|<=1, H(L)>=2 exp(-3^(2n)/2)>0.

For L>=2, use the zero-root interval y=L^(-n/m)u, |u|<=1. There |y|<=1 and |y-L|<=L+1<=3L/2, so

    H(L) >= 2 exp(-(3/2)^(2n)/2) L^(-n/m).                 (1)

The lower-bound exponent is therefore order-sensitive and correctly tied to the zero root. A second-root lower bound is unnecessary.

The inner moment is at most (2L)^alpha H(L). For y>2L, |y-L|>=|y|/2; for y<-2L, |y-L|>=|y|. Thus both tails obey h_L(y)<=exp(-c_n |y|^(2p)), c_n=2^(-2n-1). If K=sup_{r>=0} r^alpha exp(-c_n r^(2p)/2), then their combined moment Q(L) obeys

    Q(L) <= 2K integral_(2L)^infinity exp(-c_n r^(2p)/2) dr
          <= (4K/c_n) exp(-c_n L).                         (2)

because r^(2p)>=r on this range. Dividing (2) by (1) gives a constant times L^(n/m) exp(-c_n L), hence at most a constant times L^alpha because L^(n/m-alpha) exp(-c_n L) is bounded on [2,infinity). This establishes

    M_alpha(lambda) <= B_(m,n,alpha)(1+|lambda|)^alpha H(lambda)

for every real lambda. Required order checks are: (m,n)=(1,1) gives L^(-1), (2,4) gives L^(-2), and (4,2) gives L^(-1/2) in (1). No argument needs m=n or an order relation.

## Relative evidence and TV constant

With delta=epsilon^(1/p), let F=rho(delta .)h_lambda, G=rho(0)h_lambda, A=integral F, C=integral G=rho(0)H(lambda), and D=||F-G||_1. The global Holder condition and the displayed moment bound give D<=theta C, where theta=A_alpha B delta^alpha(1+|lambda|)^alpha/rho(0). Thus |A/C-1|<=theta. For theta<1 the actual normalizer satisfies A>=C-D>=(1-theta)C. Since ||F/A-G/C||_1<=2D/A and d_TV is one half of that norm, d_TV<=theta/(1-theta). The factor is exact.

Finally delta^alpha(1+|lambda|)^alpha=(delta+|tau|)^alpha tends to zero precisely on the stated coalescing paths. Fixed nonzero tau remains excluded: for m=n=1 a nonconstant bounded Lipschitz prior has distinct contact weights rho(0),rho(tau), unlike the one-weight canonical target.

## Current-source replay

Checked main.tex SHA-256:
f013b31dee3695082f9ce35a4989d0a72e225590050e03297cc9e188dbd5a21c

Two pdflatex passes on 2026-09-21 with output directory /tmp/nsr_r4_global_moment_audit produced an eight-page A4 PDF. The second-pass log has no Warning, Undefined, Overfull, Underfull, LaTeX Error, or ! diagnostic. PDF SHA-256:
58e942adac09b946a3a1330deb690592fa7a05e0dab646a4bc3213d404937b94

## Disposition

No strict proof gap was found. The theorem remains a literal scalar, globally Holder, coalescing-path result. R4 remains priority_unverified.