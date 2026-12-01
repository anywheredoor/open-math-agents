# Global real heat collision and a positive Mellin kernel for $E_{57715}$

For $E:y^2=x^3-57715^2x$, put $F(z)=\alpha\Lambda(E,1+z)$ with $\alpha=2\pi/\sqrt N$. The folded Mellin kernel $G$ has exactly two sign changes on $t>0$. Its even second primitive $K$ has one. Consequently the heat collision that gives central order four is unique on the entire real time axis. At the undeformed time, the entire function left after subtracting the quadratic term and dividing by $z^4$ is the Mellin transform of a strictly positive kernel. The second derivative is still the coefficient of a possible derivative jump at the origin of that kernel. [Local collision and small second derivative](congruent-heat-collision-57715.md)

## Exact sign changes from the Fourier coefficients

Put $w=\alpha e^t$ and $f(w)=\sum_{n\ge1}a_n e^{-nw}$, so $G(t)=w f(w)$. A signed value or derivative certificate on the following finite intervals comes from directed integer arithmetic:

| Range of $w$ | Quantity | Sign |
|---|---|---|
| $[1/60000,1/1000]$ | $f$ | positive |
| $[1/1000,3/2500]$ | $f'$ | negative |
| $[3/2500,1/5]$ | $f$ | negative |
| $[1/5,1/4]$ | $f'$ | positive |
| $[1/4,2]$ | $f$ | positive |

We have $1/60000<\alpha<1/1000$. For $w\ge2$, set $q=e^{-w}<1/7$. The first term is $q$, and
\[
\sum_{n\ge2}|a_n|q^n\le2q\big((1-q)^{-2}-1\big)\le \frac{13}{18}q<q.
\]
Continuity and the strict derivative tests prove that the two transitions contain one simple zero each. Let their positions in the $t$ variable be $t_1,t_2$. The sign pattern is $+,-,+$, and $t_2<30$. [Directed sign certificate](../mellin_congruent_signs_57715.py)

For the replay, subdivide into slabs with center $a$ where $w=a(1+x)$ and $|x|\le r\le1/11$. Retain indices $n<M=\lceil64/a\rceil$. The degree-eleven Taylor coefficients of $a f(a(1+x))$ below this cutoff are computed from the exact weighted polynomials $\sum_{n<M} a_n n^k q^n$, with $q=e^{-a}$. On $|x|=1/2$ the retained polynomial has absolute value at most $8/a$ by the Euler coefficient bound $|a_n|\le2n$. The omitted terms have absolute value at most
\[
B_a=\frac{8(64+a+4)}{a}(3/8)^{32},
\]
using $1/(1-e^{-a/2})\le1+2/a\le4/a$. Summing Cauchy coefficient majorants gives the value remainder $(8/a)(2r)^{12}/(1-2r)$ and the derivative remainder $(16/a)(2r)^{11}(12-22r)/(1-2r)^2$. The omitted terms contribute at most $B_a$ or $2B_a/(1-2r)^2$, respectively. The derivative is in $x$ and has the sign of $f'(w)$. These bounds certify whole intervals between evaluation points. [Exact Gaussian Fourier coefficients](congruent-rank-four-57715.md#independent-fourier-enclosure)

## One crossing after two integrations

As in the local analysis, $K(t)=\int_t^\infty (u-t)G(u)\,du$ is even, $K''=G$, $\int_{0}^\infty G=0$, and $\int_{\mathbb R}e^{zt}K(t)\,dt=F(z)/z^2$. On $t>0$, $K'(t)=\int_0^t G(u)\,du$. It is positive up to $t_1$, strictly decreasing on $(t_1,t_2)$, and negative from $t_2$ onward by the positive tail of $G$. Hence $K$ first strictly increases and then strictly decreases to zero. If $K(0)\ge0$, then $K$ is nonnegative everywhere. Write $b_0=F''(0)/2$ and $b_1=F^{(4)}(0)/24$. The earlier enclosure gives $|b_0|<5\cdot10^{-21}$ and $b_1>483$. Also $\int_{30}^\infty t^2|K(t)|\,dt<1$ by $|K(t)|\le120000e^{-t-t^2}$ there. Nonnegativity would imply $b_1\le 900 b_0/2+1$, a contradiction. Therefore there is a unique $c\in(0,t_2)$ such that $K(t)<0$ for $0\le t<c$ and $K(t)>0$ for $t>c$.

## Real zeros at every heat time

With the deformation of the local analysis, the zero test for real $z=s\ge0$ after removing the permanent factor $z^2$ is
\[
C(\lambda,s)=2\int_0^\infty e^{\lambda(t^2-c^2)}\frac{\cosh(st)}{\cosh(sc)}K(t)\,dt=0.
\]
For every $s\ge0$, the integrand differentiated in $\lambda$ is positive off the crossing. The function $C(\cdot,s)$ is therefore strictly increasing. It tends to $+\infty$ and $-\infty$ at the two respective ends of the real time axis: on each end, the wrong-sign contribution stays bounded while a fixed interval strictly inside the corresponding sign region gives exponential growth. At $s=0$ this proves that the collision time $\lambda_*$ is the unique one on all of $\mathbb R$. [Lean strict monotonicity lemma](../CongruentHeatGlobal.lean)

For each $\lambda$, $C(\lambda,s)$ is strictly increasing on $s\ge0$. For $s>0$ the derivative of the logarithm of the hyperbolic cosine ratio is $t\tanh(st)-c\tanh(sc)$, which has the sign of $t-c$. As $s\to\infty$, the contribution of a fixed interval with $t>c$ grows exponentially while the contribution from $0<t<c$ remains bounded. Thus there is exactly one simple opposite pair of noncentral *real* zeros for $\lambda<\lambda_*$ and there are no noncentral real zeros for $\lambda\ge\lambda_*$. The positive root decreases from infinity to zero as $\lambda$ increases to $\lambda_*$, since for each $s>0$ the equation also has a unique real solution in $\lambda$, strictly decreasing with $s$. At the undeformed time this gives a global real-zero classification by the sign of $L''(1)$.

## Positive kernel for the fourth and higher Taylor coefficients

For $t\ge0$, set $B_+(t)=\int_t^\infty(u-t)K(u)\,du$ and extend it by $B(t)=B_+(|t|)$. This is positive for $t\ge c$. It is concave on $[0,c]$, so positivity there follows from the values at the endpoints. To bound $B_+(0)$, set $I=\int_0^\infty(t-c)K(t)\,dt>0$. Since $c<30$ and the integrand defining $I$ is nonnegative, we have
\[
482<b_1-c^2 b_0/2=\int_0^\infty(t^2-c^2)K(t)\,dt<60 I+1.
\]
The second inequality uses the preceding tail bound. Thus $B_+(0)=I+c b_0/2>0$ even if $b_0$ is negative. Integrating twice on the positive half-line gives the exact decomposition
\[
F(z)=b_0z^2+z^4 R(z),\qquad R(z)=\int_{\mathbb R} e^{zt}B(t)\,dt.
\]
This shows, for example, that the Hankel matrices $[R^{(i+j)}(x)]_{0\le i,j\le m}$ are strictly positive definite at every real $x$. A nonzero real polynomial $P$ gives the quadratic form $\int P(t)^2 e^{xt}B(t)\,dt>0$. In particular all even derivatives of $F$ at zero from order four onward are strictly positive. These inequalities hold for either possible central order. The exact weak BSD condition for this curve is differentiability of $B$ at zero: its right derivative is $-b_0/2$, and the left derivative is $b_0/2$. The Fourier sign argument controls the shape of $B$ and leaves this derivative jump undetermined.

## An oldform test preserving all good-index Fourier coefficients

Put $d=57715$ and let $f_1$ be the normalized level-32 form of $y^2=x^3-x$. At level $N=32d^2$ use the rational cusp form
\[
h(\tau)=5d\,f_1(5d\tau)+(d/5)f_1((d/5)\tau)-2d\,f_1(d\tau).
\]
The three dilation indices divide $d^2$. They are all multiples of $d/5=7\cdot17\cdot97=11543$. Thus $f_E+\varepsilon h$ has the same coefficients as $f_E$ at every index prime to $N$, at every index below $11543$, and at every prime power, including the bad prime powers. Its Fricke sign is $+1$ in the completed functional equation. Indeed the folded kernel of $m f_1(m\tau)$ at level $N$ is the level-32 kernel translated by $\log(m/d)$. If $F_1$ is the normalized level-32 completion, the summand added to $F$ is exactly
\[
\varepsilon F_h(z)=2\varepsilon\big(\cosh(z\log5)-1\big)F_1(z).
\]
This product is even and vanishes exactly at zero to order two when $\varepsilon\ne0$. Its coefficient of $z^2$ before scaling by $\varepsilon$ is $(\log 5)^2 F_1(0)>1/50$. To see the lower bound, the eta product $f_1(\tau)=\eta(4\tau)^2\eta(8\tau)^2$ is positive on the entire positive imaginary ray. Its first Fourier term gives $f_1(iw/(2\pi))\ge (5/18)e^{-w}$ on $2\le w\le3$ by the same tail bound used above. The Fricke-reflected integral then gives $F_1(0)>5/243$, and $\log 5>1$. [Level-32 eta product](https://arxiv.org/pdf/2103.06154#page=8)

For $|\varepsilon|\le10^{-17}$ the exact two-sign-change certificate remains valid. The replay uses margin $10^{-6}$ for $a f(w)$ or $a^2 f'(w)$, with $a$ the center of each slab in $w$. The coefficient bound for $h$ is $|h_n|\le8n$. On those slabs $w\ge(10/11)a$, so the perturbations before scaling by $\varepsilon$ satisfy
\[
|a h(w)|\le 8a/w^2<10^7,\qquad |a^2 h'(w)|\le 64a^2/w^3<10^7.
\]
Here $h(w)$ abbreviates the Fourier series at $q=e^{-w}$, and the derivative estimate follows from $n e^{-nw/2}\le2/w$ and $\sum n e^{-nw/2}\le4/w^2$. For $w\ge2$ the coefficient bound $(2+8|\varepsilon|)n\le(5/2)n$ still makes the normalized first coefficient dominate. Also $|F_h^{(4)}(0)|\le16\cdot60000\cdot4!$ by the geometric Fourier bound and Fricke reflection, so the fourth derivative stays positive.

As $|b_0|<5\cdot10^{-21}$, the unique real $\varepsilon$ cancelling the perturbed quadratic coefficient has absolute value less than $2.5\cdot10^{-19}$. Rational parameters arbitrarily close to it on either side give strictly positive or strictly negative second derivatives while retaining the bound $10^{-20}$, the exact central value zero, and the Fourier sign pattern. The perturbation changes the coefficient at $11543$ by $\varepsilon\cdot11543$. At this index the elliptic newform coefficient vanishes by coprime multiplicativity and the additive Euler factors. More generally, for a nonzero linear combination of these level-32 dilates with indices $m>1$ dividing $d^2$, its smallest dilation index with nonzero scalar has a nonzero Fourier coefficient. The corresponding index is divisible by a bad prime. Thus enforcing the vanishing of every coefficient divisible by an odd bad prime removes this entire space of perturbations. The complete good-index Fourier series, individual prime-power coefficients, modular level, Fricke relation and certified sign pattern all allow both signs in the ambient cusp-form space. The full elliptic newform condition distinguishes the arithmetic point from this family.
