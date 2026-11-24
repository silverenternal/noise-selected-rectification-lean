# Residual sublevel mass and Gaussian evidence

Scope: a probability measure mu, a measurable nonnegative residual size rho (instantiate rho(x)=norm(R(x))), sublevel mass V(t)=mu.real {rho<=t}, and genuine Gaussian evidence Z(epsilon)=integral exp(-rho^2/(2 epsilon^2)).

First prove likelihood integrability from its [0,1] bound, the necessary lower estimate exp(-t^2/(2epsilon^2))*V(t)<=Z(epsilon), the requested V(epsilon)<=exp(1/2)*Z(epsilon), and the exact single-threshold split upper estimate Z(epsilon)<=V(t)+exp(-t^2/(2epsilon^2)). These require no caller-provided integral budget.

For sharp power-law sufficiency, seek an elementary integer-shell majorant: for y=rho/epsilon and n=floor(y), exp(-y^2/2)<=exp(1/2)*exp(-n). Thus the Gaussian is bounded by an explicitly summable geometric series of nested sublevel indicators {rho<=(n+1)epsilon}. Local V(t)<=C*t^q is extended for the restricted head {rho<=delta} by the bound at min(t,delta); the exterior contributes exp(-delta^2/(2epsilon^2)). Polynomial-times-geometric summability derives a finite constant depending only on q. q is a natural number in this first formal interface, matching project derivative ranks.

This is a formal classical sublevel/Laplace estimate, not a novelty claim or a Tauberian equivalence without hypotheses. Local volume asymptotics and intrinsic G_q comparisons remain separate geometric inputs.
