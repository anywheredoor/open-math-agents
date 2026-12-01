# A common nonzero limit at every good prime

For $E=234446.a1$, agreement of the complex additive limits across all good auxiliary primes still permits a nonzero limit under the full finite Mazur–Tate norm laws, the finite functional equations, and fourth augmentation. The recovered Fourier series can even be a genuine cusp form with every odd-prime Hecke eigenvalue of $E$. The additional condition detected by this construction is the original bad-prime Euler relation in the recovered additive Fourier coefficients.

Let $N=234446$, let $\Theta_M$ be the genuine plus packet in the unit group ring modulo $M$, and use its fixed integral normalization. Take the profinite unit $\sigma$ with $2$-adic component 1 and other local components equal to 2. Define
$$
\Xi_M=([\sigma_M]+[\sigma_M]^{-1}-2)^2\Theta_M.
$$
The multiplier is compatible with restriction and transfer, fixed by inversion, and equal to $[\sigma_M]^{-2}([\sigma_M]-1)^4$. Thus these packets are integral, even, and in the fourth augmentation power, with every finite norm and functional equation preserved. [Mazur–Tate norm relations and integrality](https://dominikbullach.github.io/MazurTate.pdf)

Use the complex-limit calculation in the preceding note and undo the fixed integral and period scaling when taking the limit. At every good prime $p\nmid N$, $\sigma_p=2$. The genuine $a_2=-1$ Euler relation gives $a_{2m}=-a_m$ and $a_{4m}=a_m$ for all $m$. Put $A=\Lambda''(1)$, $F(t)=f(it/\sqrt N)$ and
$$
B_i=2\int_{2^i}^{\infty}F(u)\log^2(u/2^i)\,du,\qquad i=1,2.
$$
The rational relabelings $2,4,2^{-1},4^{-1}$ respectively give additive limits $-A/2,A/4,B_1,B_2$. Hence for the artificial packets the common limit is
$$
C=\frac{33}{4}A+B_2-4B_1.
$$

## Exact negative sign

Put $l=\log2$ and $w(x)=(x-2l)_+^2-4(x-l)_+^2$, where $x_+=\max(x,0)$. Let $s=\log t_1$, $t=\log t_2$ be the logarithms of the two sign-change heights, with $t_1\in(4,5)$ and $t_2\in(65,70)$. Set $d=-3+4l/(s+t)$, $e=4lst/(s+t)$ and
$$
R(x)=w(x)-(d x^2+e).
$$
For $x\ge2l$, $w(x)=-3x^2+4lx$ and $R(x)=-[4l/(s+t)](x-s)(x-t)$. For $0\le x\le2l$, $w(x)\le-3x^2+4lx$, so the same right side is an upper bound. Since $2l<s<t$ and the verified signs of $F$ are $+,-,+$, it follows that $R(\log u)F(u)\le0$ on all $u\ge1$.

On $500\le u\le501$ both $\log u-s$ and $\log u-t$ exceed 1. Also $l>1/2$ and $s+t<7$, so $4l/(s+t)>1/4$. The lower bound $F(u)>1/20000$ follows by writing $q=e^{-\alpha u}$ for $\alpha=2\pi/\sqrt N$, using $1/10000<q<1/100$, and bounding the terms after the leading $q$ by $\sum_{m\ge2} m^2 q^m<q/2$. These bounds use $1/80<\alpha<1/70$, $e^8<10000$ and $e^5>100$. Thus the residual integral is at most $-1/80000$. Since the constant moment vanishes exactly,
$$
C=(33/4+d)A+2\int_1^\infty R(\log u)F(u)\,du<-1/50000
$$
by the independent bound $|A|<10^{-28}$ and $0<33/4+d<7$. Lean checks the chord identity, nonpositive integrand, integral over the unit-length interval, and final numerical domination. The use of the sign certificate and the completed Mellin transform is classical.

## Additive Euler relation and arbitrarily long initial agreement

At all the good auxiliary primes the altered packet's limiting Fourier primitive is
$$
\frac{33}{4}\lambda_f(z)-4\lambda_f(2z)+\lambda_f(4z),
\qquad
\lambda_f(z)=\sum_{m\ge1}\frac{a_m}{m}\exp(2\pi i m z).
$$
Indeed the direct relabeling by $2^j$ scales the primitive's limiting coefficients by $(-1/2)^j$ and the inverse relabeling pulls it back by $z\mapsto 2^j z$. Its holomorphic weight-two derivative is
$$
G(z)=\frac{33}{4} f(z)-8f(2z)+4f(4z).
$$
Lean verifies that this is a cusp form at level $4N=937784$ via the three standard level degeneracy maps. Each dilation has the original Hecke eigenvalue at every odd prime, including the odd bad prime's $U$-eigenvalue, by the coefficient formula and coprimality of the dilation with the odd prime. At 2 the first Fourier coefficients are $G_1=33/4$ and $G_2=-65/4$, so the actual $G_2=-G_1$ Euler relation fails.

More generally, any Laurent polynomial in the same dyadic relabeling has a limiting Fourier primitive which is a finite sum of dyadic dilations of $\lambda_f$. If its recovered coefficient sequence satisfies the original multiplicative relation at 2, the higher dilations vanish. On the coefficients at $2^n$, this follows from the geometric convolution $h_n=\sum_{j=0}^n v_j(-1)^{n-j}$, where $v_j$ is the coefficient of $f(2^j z)$ in the holomorphic form. It has $h_{n+1}=-h_n+v_{n+1}$ identically, while the original Euler relation requires $h_{n+1}=-h_n$. The implication is checked in Lean.

One can make these examples agree with any prescribed finite initial segment of the original Fourier coefficients after normalizing the leading coefficient. Replace the odd local components 2 by $g=2^k$ and retain 1 at 2. The recovered form is
$$
(6-4v+v^2) f(z)-4g f(gz)+g^2 f(g^2z),\qquad v=(-1/2)^k,
$$
and its normalized coefficients below $g$ agree with those of $f$. The common limit is $(6-4v+v^2)A+B(g^2)-4B(g)$ with $B(d)=2d\int_1^\infty F(dt)\log^2(t)\,dt$. If $A\ne0$, it tends to $6A$ as $g\to\infty$. If $A=0$, it is strictly negative for all sufficiently large $g$, since $B(g)>0$ and $B(g^2)/B(g)\to0$. For the last assertion use $B(g)\gg g e^{-3\alpha g}$ on $[2,3]$ once $g$ is large, and $B(g^2)\ll e^{-\alpha g^2}$ by the tail of the Fourier series. Thus no finite initial segment suffices for this extra condition either.

The packets in this construction satisfy the finite norm relation at 2 as well. It is the additive Euler relation on the recovered holomorphic coefficients, rather than the finite relation at 2, that excludes the altered Fourier series. The exact vanishing for the genuine curve's own series remains unresolved.
