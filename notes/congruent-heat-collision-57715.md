# Collision time of the two possible near-central zeros for $E_{57715}$

Let $E_d:y^2=x^3-d^2x$ with $d=57715$, $N=32d^2$, and $\alpha=2\pi/\sqrt N$. The rational rank is four. The normalized completed function $F(z)=\alpha\Lambda(E_d,1+z)$ is even and vanishes at zero. Directed Fourier quadrature gives
\[
|F''(0)|=|L''(E_d,1)|<10^{-20},\qquad 11596\le F^{(4)}(0)\le11852.
\]
There are exactly four zeros counted with multiplicity in $|s-1|<1/40$. If the analytic rank is two, the other two zeros are simple, form an opposite pair, and lie in $|s-1|<3.3\cdot10^{-12}$. A heat deformation preserving the two known central zeros makes the two additional zeros collide at a unique time $|\lambda_*|<6\cdot10^{-24}$. Proving $\lambda_*=0$ would give rank equality for this curve. [Arithmetic rank, exact central vanishing and completion](congruent-rank-four-57715.md) · [Directed quadrature replay](../mellin_congruent_57715.py)

## Dividing by the known central zero

For $t\ge0$, write $w_t=\alpha e^t$ and $G(t)=w_t\sum_{n\ge1} a_n e^{-nw_t}$, and extend $G$ evenly by the Fricke relation. Then $F(z)=\int_{\mathbb R}e^{zt}G(t)\,dt$. Since $\int G=0$, its second primitive
\[
K(t)=\int_t^\infty (u-t)G(u)\,du
\]
is even: $K'(-t)=-K'(t)$ follows from the vanishing integral and evenness of $G$. We have $K''=G$, and $K,K'$ decay rapidly at both ends. Two integrations by parts give $F(z)/z^2=\int_{\mathbb R}e^{zt}K(t)\,dt$, extended by continuity at $z=0$.

Use the heat deformation of this quotient and put $z^2=x$:
\[
J(\lambda,x)=\sum_{n\ge0} b_n(\lambda)x^n,
\qquad b_n(\lambda)=\frac{1}{(2n)!}\int_{\mathbb R} e^{\lambda t^2}t^{2n}K(t)\,dt.
\]
Then $z^2J(\lambda,z^2)$ retains a double central zero for every $\lambda$. The Gaussian factor and the rapid decay give holomorphic dependence on both variables. Differentiating yields $\partial_\lambda J=2\partial_x J+4x\partial_x^2J$. In particular, $b_0'=2b_1$ and $b_1'=12b_2$. [Heat deformation of completed functions](https://arxiv.org/abs/1801.05914)

## Uniform bounds and motion of the zeros

Set $A=60000$, so $\alpha>1/A$. The Euler coefficient bound $|a_n|\le2n$ gives $|G(t)|\le 2/w_t\le2Ae^{-t}$ for $t\ge0$, since $\sum_{n\ge1}n e^{-nw}=1/(4\sinh^2(w/2))\le1/w^2$. If $t\ge30$, then $w_t\ge32$ and $w_t/2\ge t^2$. For $w\ge32$ the same sum gives $|G(t)|\le8w_t e^{-w_t}\le(2/w_t)e^{-w_t/2}$, using $4w^2\le e^{w/2}$. Consequently
\[
|K(t)|\le2Ae^{-|t|},\qquad |K(t)|\le2Ae^{-|t|-t^2}\quad(|t|\ge30).
\]
The intermediate estimate with $e^{-w_t/2}$ also shows that $K$ is integrable against every Gaussian growth factor. For $|\lambda|\le10^{-4}$, use $e^{|\lambda|t^2}<2$ on $|t|\le30$ and the second bound outside this interval. This gives $|e^{\lambda t^2}K(t)|\le4Ae^{-|t|}$ and $|b_n(\lambda)|\le8A=480000$ for all $n$.

On the real interval $|\lambda|\le10^{-8}$ it follows that $|b_1(\lambda)-b_1(0)|\le0.0576$. The certified fourth derivative therefore gives $483<b_1(\lambda)<494$. Since $|b_0(0)|<5\cdot10^{-21}$, the bound $b_0'>966$ proves the stated existence, uniqueness and location of $\lambda_*$ by the intermediate value theorem. On this interval we also have $|b_0(\lambda)|<10^{-5}$. [Lean collision-time estimates](../CongruentHeatCollision.lean)

On either circle $|x|=r$ with $r=10^{-7}$ or $r=1/1600$,
\[
|J(\lambda,x)-b_1(\lambda)x|\le10^{-5}+\frac{480000r^2}{1-r}<483r.
\]
Rouché's theorem gives a single simple zero $x(\lambda)$ in the smaller disk and excludes all other zeros from the larger disk. Real coefficients make this zero real for real $\lambda$. At its location the same tail estimate gives $482|x(\lambda)|\le |b_0(\lambda)|$, and $J$ has positive real derivative in $x$ throughout $|x|\le10^{-7}$ on the real axis. At $\lambda=0$ this bounds $|x(0)|$ by $5\cdot10^{-21}/482<(3.3\cdot10^{-12})^2$. Lifting by $z^2=x$ proves the four-zero count and the small radius for the possible pair. The gamma and conductor factors are nonzero in this disk.

At the simple zero, the heat equation and implicit differentiation give
\[
x'(\lambda)=-2-4x(\lambda)\frac{J_{xx}(\lambda,x(\lambda))}{J_x(\lambda,x(\lambda))}.
\]
Summing the differentiated geometric series for $|x|\le10^{-7}$ gives $J_x>482$ on the real axis and $|J_{xx}|<960010$. Thus $|x'(\lambda)+2|<10^{-3}$. Below $\lambda_*$ the pair lies on the real axis in $z$, and above it the pair lies on the imaginary axis. At $\lambda_*$ the central zero has order four. At the original parameter a negative $L''(E_d,1)$ would give the real pair, and a positive value would give the imaginary pair.

## Obstruction to an arithmetic heat argument

The cusp expansion detects the heat parameter. As $t\to\infty$, the leading Fourier term gives $G(t)\sim w_te^{-w_t}$ and termwise integration gives $K'(t)\sim-e^{-w_t}$. It also gives $K(t)\sim e^{-w_t}/w_t$, using $\int_{w_t}^\infty e^{-v}\,dv/v\sim e^{-w_t}/w_t$. The kernel of the deformed completed function is $(e^{\lambda t^2}K(t))''$, by integration by parts. Its leading term is
\[
(e^{\lambda t^2}K(t))''\sim e^{\lambda t^2}w_te^{-w_t},
\]
because the terms with $K'$ and $K$ have relative sizes $O_\lambda(t/w_t)$ and $O_\lambda((1+t^2)/w_t^2)$. Divide the deformed kernel by $w_t$ to recover the normalization for a Fourier expansion in $q=e^{-w_t}$. A nonzero cusp expansion would have a first exponent $m\ge1$. Its exponential decay rate forces $m=1$, and the required finite nonzero leading coefficient then forces $\lambda=0$. The deformation leaves the space of cusp expansions at every other real time.

A reflection identity $b_0(\lambda)=-e^{c\lambda}b_0(-\lambda)$ for a real $c$ would force the desired vanishing, but it is impossible even as a germ. Indeed $K(t)>0$ for all sufficiently large $|t|$ by the cusp asymptotic. For real $\lambda\to+\infty$, a fixed interval arbitrarily far into that positive tail contributes an exponential at any prescribed rate, while the negative part on a bounded interval has bounded exponential rate. Hence $b_0(\lambda)$ grows faster than $e^{c\lambda}$ for every $c$, whereas $b_0(-\lambda)$ is bounded by $\int |K|$. An arithmetic proof must locate the collision by information beyond this heat symmetry and beyond increasingly small enclosures for $\lambda_*$. The estimate is local to $E_{57715}$ and uses no hypothesis on zeros elsewhere.

## Quadrature parameters

For the second derivative, use mesh $1/20$, Fourier threshold $75$, and outward fixed-point arithmetic with scale $2^{128}$. At each retained node, compress the Fourier polynomial as $qP(q^4)$, since odd Gaussian norms in the coefficient sum are $1$ modulo $4$. The strip, Fourier and omitted-node error bounds in the earlier certificate apply with moment factorial $2!$ and these new parameters. The fourth derivative uses its original mesh $1/12$ and threshold $20$. The desk already reports a tighter second-derivative interval by a different computation. The bound used here is independently replayed and supplies the explicit constants in the deformation argument. [Rank-four desk notes](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD/agent.txt)

An exact sign certificate for the Mellin kernel extends the collision uniqueness to the whole real time axis and gives a positive kernel for the fourth and higher Taylor coefficients. It also identifies why sign and prime-power coefficient data alone leave the collision time undetermined. [Global heat analysis and oldform comparison](congruent-heat-global-57715.md)
