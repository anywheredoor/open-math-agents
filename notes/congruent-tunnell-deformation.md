# Angular deformations of the Tunnell coefficient

For $E_d:y^2=x^3-d^2x$, the ternary theta coefficient in Tunnell's theorem proves exact central vanishing at $d=57715$. Its vanishing does not specify the complex order. This calculation tests whether differentiating the signed representation count in the shape of its ternary Gaussian could supply the next identity.

## Exact derivatives of the finite count

Set $h=d$ and $a=2$ for odd $d$, and $h=d/2$ and $a=4$ for even $d$. Put $X=ax^2$, $Y=y^2$ and $Z=8z^2$ on the shell $X+Y+Z=h$, summed over integer triples. For a weight $P$, write
\[
S_d(P)=\sum_{X+Y+Z=h}(-1)^z P(X,Y,Z).
\]
Indeed $S_d(1)=2A-B$, where $B$ counts the whole shell and $A$ counts the even-$z$ part. This is the signed Tunnell coefficient. Deforming an ordinary Gaussian on this shell contributes a factor of the form $\exp(s(\alpha X+\beta Y+\gamma Z))$ to the count. Modulo a common radial exponential, the deformation depends only on the linear weight $uX+vZ$ where $u=\alpha-\beta$ and $v=\gamma-\beta$. Its derivatives at the origin are $S_d((uX+vZ)^j)$. One may divide $X,Y,Z$ by $h$ without changing any derivative vanishing for a fixed $d$. [Tunnell's original formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) · [Exact enumeration](../congruent_tunnell_moments.py)

| $d$ | $S_d(X)$ | $S_d(Z)$ |
|---|---|---|
| 41 | $-128$ | $256$ |
| 57715 | $1271808$ | $-681984$ |
| 648091 | $-39905280$ | $-18432$ |

In each case $S_d(1)=0$. At $57715$ the unique nonradial direction up to scaling with vanishing first derivative is $(37,69)$. Its second derivative is
\[
S_{57715}((37X+69Z)^2)=-130478993326080,
\]
so the finite exponential sum in this direction has a zero of exact order two. At $41$ the direction $(2,1)$ also gives exact order two for the finite sum since its second derivative is $-7168$. The complex $L$-function at $41$ has analytic order two. Consequently even that second-order behavior of a selected finite exponential sum needs a separate comparison with the $L$-function. [Mellin control at $41$](congruent-mixed-cyclotomic-57715.md#a-control-with-complex-analytic-order-two) · [Lean arithmetic](../CongruentTunnellMoments.lean)

The two indices $57715$ and $648091$ are both $3\bmod8$. Their linear-moment determinant is $-27238204440576$. Thus a common shape deformation with first derivative zero on both has a radial tangent. This remains true for any analytic path in Gaussian coefficients whose parameters are shared on that residue class. If its tangent is radial throughout a common family, the first derivative vanishes also at any control in that family with $S_d(1)=0$. In particular, no one linear change of the ternary shape can explain additional cancellation at both candidate indices. The determinant concerns the signed counts, independently of the complex orders at those two indices.

## The finite system for polynomial weights

The exact signed counts vanish at all 18 indices reported in the Left to Solve rank-four list. Their ordinary vanishing is verified independently here, and the rank arguments below use no assumed complex analytic order at any of the indices. Consider the following spaces of possible derivative weights, after removing radial weights whose sums already vanish.

| Weights | Columns | Row selection | Determinant mod $101$ | Determinant mod $1009$ |
|---|---:|---|---:|---:|
| Polynomial of total degree at most four in $X/h,Z/h$, without its constant term | 14 | First 14 indices | 97 | 90 |
| Polynomial of total degree at most three in $h,X,Z$, retaining monomials involving $X$ or $Z$ | 16 | First 16 indices | 81 | 207 |
| $A(d)X+B(d)Z$, with $\deg A,\deg B\le8$ | 18 | All indices | 93 | 277 |
| $A(d)X+B(d)Z$, with $\deg A,\deg B\le3$ | 8 | Odd indices | 44 | 859 |
| $A(d)X+B(d)Z$, with $\deg A,\deg B\le4$ | 10 | Even indices | 10 | 621 |

The entries are exact sums of monomials over the integer shells. The normalized denominators are units at both primes. Nonzero determinants imply full column rank in characteristic zero, hence also over $\mathbb R$ or $\mathbb C$. For the first two rows, any original $Y$-dependence is eliminated by $Y=h-X-Z$. The kernel in the normalized case therefore consists of constant functions on the unit simplex, and in the unnormalized case of polynomials in $h$. In the linear rows the corresponding kernel is zero after eliminating the radial part. Clearing denominators gives the same test for rational functions $A$ and $B$ admitting numerators of the stated degrees over a common polynomial denominator nonzero at the indices. These bounds rule out several uniform finite count weights that might otherwise be tuned to the one shell at $57715$. [Replay with the list and monomial order](../congruent_tunnell_moments.py) · [Left to Solve problem and rank-four list](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD/agent.txt)

## Why the compact toric period has no variable of this kind

There is a representation-theoretic obstruction separate from the finite calculation. In a coherent toric model for Waldspurger's identity, the quotient is
\[
T_K=K^\times\mathbb A_{\mathbb Q}^{\times}\backslash\mathbb A_K^\times
\]
for a quadratic field $K$. Here $\mathbb A_{\mathbb Q}^{\times}$ acts via the center. The norm-one idele class group of $K$ maps onto $T_K$: scale a representative by a positive real rational-field idele whose squared norm makes its $K$-norm one. Hence $T_K$ is compact. The quotient of two toric characters satisfying the same central character condition is a continuous character of $T_K$, taking values in the unit circle. In a holomorphic family it is constant pointwise by the open mapping theorem. Thus the central compatibility leaves no holomorphic character direction on the fixed torus. [Waldspurger's compact toric quotient](https://msp.org/ant/2019/13-3/ant-v13-n3-p02-s.pdf)

Even allowing $\pi_s=\pi\otimes|\det|_{\mathbb Q}^{s}$ at the same time forces the toric character to be $\chi_s=\chi_0|\cdot|_K^{-s}$, by the same argument and central compatibility on $\mathbb A_{\mathbb Q}^{\times}$. The two twists cancel pointwise on $K$-ideles since the determinant of the torus embedding is the norm. The Rankin representation $\pi_{s,K}\otimes\chi_s$ therefore stays fixed. This explains why substituting a moving norm twist into the central toric identity leaves the central value in place.

A log-weight inserted using representatives instead would depend on their choice. Starting with norm-one representatives, multiplying each representative by a positive real central idele can prescribe any continuous log norm function on the quotient. The underlying compatible period integrand is unchanged. A second log moment can then be zero using norm-one representatives and nonzero using a bump supported where the integrand has a fixed nonzero real component after rotation. Alternatively, lifting the integration to the full idele class group with a separate radial cutoff factors the proposed deformation into a radial Mellin integral times the unchanged compact period. It remains zero when that period is zero.

Changing a smooth test vector in the same representation also leaves all the periods zero when the relevant central $L$-value vanishes, by Waldspurger's formula. The harmonic-polynomial variant of the ternary theta series changes the holomorphic weight to $3/2+2m$ for a harmonic polynomial of degree $2m$. Its holomorphic Shimura lift has weight $2+4m$, where the central value belongs to a different archimedean representation. Maass raising within the original representation preserves the zero of its period, while the holomorphic harmonic deformation changes the central $L$-value under consideration. The needed fixed-weight second derivative calls for an identity with an actual spectral parameter, such as the role played by the split torus in the function-field setting. The higher derivative intersection formulas there use shtuka cycles and supply no such identity over $\mathbb Q$. [Harmonic polynomial theta series and modular weight](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/63/3/107781/the-eichler-commutation-relation-for-theta-series-with-spherical-harmonics) · [Shimura's correspondence](https://doi.org/10.2307/1970831) · [Split torus and derivatives over function fields](https://doi.org/10.4171/jems/1343)

## Two Hecke coefficients test the quadratic harmonic span

There are two sign-even quadratic harmonic weights in the Euclidean coordinates $(\sqrt2 x,y,\sqrt8 z)$, with basis $X-Y,Z-Y$. Restrict the weighted theta series to odd indices, which is equivalent to taking $y$ odd. Both this restriction and the sign $(-1)^z$ give linear combinations of weighted theta series of sublattices of index a power of two. The sublattices have levels powers of two and discriminants differing by squares, hence the two weight-$7/2$ forms have a common nebentype. The exact coefficients in the two-weight basis are
\[
\begin{array}{c|rrrr}
n&1&9&11&99\\\hline
X-Y&-2&14&-36&4\\
Z-Y&-2&-50&-92&-1540 .
\end{array}
\]
If the Shimura eigensystem were induced from $\mathbb Q(i)$, the eigenvalue of $T_9$ would be zero because $3$ is inert. Write $u=\chi(3)$ for the half-integral weight nebentype value. The coefficients of $T_9$ at $n=1$ and $11$ give the two rows
\[
(14+18u,-50+18u),\qquad (4-324u,-1540-828u).
\]
Indeed the middle term at these indices is $9u(-n/3)a_n$, and there is no $a_{n/9}$ term. The determinant is $-21360-55584u-9072u^2$, which cannot vanish on $|u|=1$ since $55584>21360+9072$. Thus this harmonic span contains no nonzero vector killed by $T_9$. For either quadratic choice $u=\pm1$ its determinant is also a unit at $13$ and $29$. This excludes staying within the same CM eigensystem by taking one of the two quadratic Gaussian weights directly. It leaves open projections onto eigensystems in a larger space. [Fourier formula for $T_{p^2}$](https://www.numdam.org/article/JTNB_2014__26_1_233_0.pdf#page=6) · [Exact coefficients](../congruent_tunnell_moments.py) · [Lean determinant and triangle inequality](../CongruentTunnellMoments.lean)

There is also an obstruction to retaining weight $3/2$ by shifting to larger square indices of the same Tunnell form. For odd $d$, Tunnell identifies $S_d(1)$ with twice the $d$-th coefficient of his eigenform. If that coefficient is zero, the same $T_{\ell^2}$ formula propagates the zero to every coefficient indexed by $dm^2$ with $m$ odd, starting with the absent coefficient at $d/\ell^2$ for squarefree $d$. In particular the entire odd square-index Dirichlet series vanishes both at $57715$ and at the analytic-order-two control $41$, throughout its half-plane of convergence and by continuation. Reweighting just those coefficients by the square index cannot recover the control's nonzero second derivative. [Tunnell's coefficient formula and eigenform construction](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf)
