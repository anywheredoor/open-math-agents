# Complex central values in deep Katz weight progressions

Let $E:y^2=x^3-d^2x$ with $d=57715$, let $K=\mathbb Q(i)$, and let $\psi$ be the Hecke character of $E$ with conductor $\mathfrak f=(f_0)$. Write $q=\mathrm N\mathfrak f$, $A=\sqrt{|d_K|q}/(2\pi)$, and $L_w(s)=L(\bar\psi^w,s)$. For a fixed positive integer $B$ divisible by $48$, write
\[
I_B(X)=\{w\in[X,2X]\cap\mathbb Z:w\equiv1\pmod B\},\qquad s_w=(w+1)/2.
\]
The moving central values and derivatives have the following limiting profile, locally uniformly for $\lambda\in\mathbb C$:
\[
\boxed{\lim_{X\longrightarrow\infty}\frac1{|I_B(X)|}
\sum_{w\in I_B(X)}L_w\!\left(s_w+\frac{\lambda}{\log X}\right)
=C_d(1+e^{-2\lambda}),\qquad C_d=\frac{12288\pi}{57715}.}
\]
In particular the complex average at the center tends to $24576\pi/57715$. The average of $L_w''(s_w)/(\log X)^2$ tends to $49152\pi/57715$. The rank-four $p$-adic Katz bound gives arbitrarily deep divisibility of the algebraic normalized central samples, simultaneously at any prescribed finite set of good split primes, by taking $B$ divisible by sufficiently high powers of those primes. The progression stays fixed as $X$ tends to infinity.

## Completed formula and the weight average

For $w\equiv1\bmod4$ the finite character is unchanged, since it takes values in the fourth roots of unity. Hence the conductor remains $\mathfrak f$. By conjugation the Dirichlet series of $\psi^w$ and $\bar\psi^w$ agree. The completion is $A^s\Gamma(s)L_w(s)$ and its sign is $+1$ on $I_B(X)$. For the sign, use the reflected Katz moments at $(a,b)=(w-1,0)$ and $(0,w-1)$ on the tame-trivial $13$-adic branch. The normalized Katz reflection has plus sign by the positive cyclotomic sign of $E$, and these two indices are multiples of $2(13-1)$. The complex functional equation computes the same pair's ratio with its sign $\varepsilon_w$. The endpoint terms are nonzero for $w>2$ by the Euler product at $s=w$, and the interpolating Euler factors at $13$ are nonzero since $w$ is odd. Comparison forces $\varepsilon_w=+1$. [Katz reflection and interpolation](katz-critical-moments.md) · [Hecke completion and Katz branch](https://aif.centre-mersenne.org/item/10.5802/aif.2206.pdf#page=17)

Let $n=\mathrm N\mathfrak a$ and $\xi(\mathfrak a)=\bar\psi(\mathfrak a)/\sqrt n$ on ideals prime to $\mathfrak f$. Denote the upper incomplete gamma ratio by $Q_u(x)=\Gamma(u,x)/\Gamma(u)$. Splitting the completed Mellin integral at $1$ and reflecting the lower half gives the exact identity
\[
L_w(s_w+z)=\sum_{(\mathfrak a,\mathfrak f)=1}\xi(\mathfrak a)^w
 \left[n^{-1/2-z}Q_{s_w+z}(n/A)
 +R_w(z)n^{-1/2+z}Q_{s_w-z}(n/A)\right],
\qquad R_w(z)=A^{-2z}\frac{\Gamma(s_w-z)}{\Gamma(s_w+z)}.
\]
Here the Mellin integral is formed from the weight-$w+1$ Hecke theta series, whose inversion has sign $+1$. Set $z=\lambda/\log X$. Uniformly for bounded $|\lambda|$, Stirling's formula gives $R_w(z)\to e^{-2\lambda}$, since $s_w\asymp X$ throughout the averaging range.

Both sums can be truncated to $n\le cX$ for a sufficiently large fixed $c$, with exponentially small error uniform in $w$ and bounded $\lambda$. In fact
\[
|Q_{s_w\pm z}(x)|\le
\frac{\Gamma(s_w\pm\Re z)}{|\Gamma(s_w\pm z)|}
2^{s_w\pm\Re z}e^{-x/2}.
\]
The ratio is bounded by Stirling uniformly in the range, and the exponential bound on the real gamma tail follows by integrating against $e^{-x/2}e^{-t/2}$. The number of Gaussian ideals of norm at most $Y$ is $O(Y)$ by the lattice count.

For $n\le cX$, the multipliers $Q_{s_w\pm z}(n/A)$ and $R_w(z)Q_{s_w-z}(n/A)$ have bounded sup norm and total variation along the progression, uniformly in $n$ and in bounded $\lambda$. To see the variation of $Q$, use
\[
Q_{s+1\pm z}(x)-Q_{s\pm z}(x)=\frac{e^{-x}x^{s\pm z}}{\Gamma(s+1\pm z)}.
\]
For $x\in[1/A,cX/A]$ and $s\asymp X$, the absolute increment is bounded by a constant times $e^{-x}x^s/s!$. Indeed $|z|\log X$ stays bounded and the gamma ratio is bounded by Stirling. The sum of those real increments over integer $s$ is at most one. The bound along a larger integer step $B/2$ follows by adding the intermediate increments. Also $R_{w+2}(z)/R_w(z)=(s_w-z)/(s_w+z)$, which gives bounded variation of the remaining multiplier. Finally $|n^{\pm z}|$ is bounded on the truncation range.

Summation by parts with the geometric sums in $\xi^B$ now bounds the absolute off-resonance contribution of one ideal by
\[
\frac{O_{B,\lambda}(1)}{\sqrt n}\min\left(1,\frac{1}{X|1-\xi(\mathfrak a)^B|}\right).
\]
The geometric sum bound is checked in Lean. [Lean bound](../KatzCriticalMoments.lean)

## The Gaussian terms away from the real axis

Every ideal prime to $2d$ has one primary generator $a+ib$ with $a$ odd and $b$ even. Its normalized Hecke value equals $(a-ib)/\sqrt{a^2+b^2}$ times the quadratic twist sign, which disappears in the $B$th power. Consequently the resonances are on the lines spanned by $B$th roots of unity. A rational slope of such a line can only be $0,\infty,1,-1$: for a rational slope $u$, the square of a unit ray direction is $(1+iu)/(1-iu)\in\mathbb Q(i)$ and must be a root of unity there. Among primary generators, only the real axis can meet these lines. On all other resonant lines the slope is an irrational algebraic number.

Let $R=\sqrt{cX}$ and $\delta=X^{-1/4}$. For a given resonant line and a lattice point $v=(a,b)$, let $\rho(v)$ be its perpendicular distance from that line. Near the corresponding angular resonance, the geometric bound is at most $O(1/(X\rho(v)))$, since $\rho(v)\le |v|$ times the angular distance. Away from all angular resonances the geometric bound sums to $O(R/X)$. To bound the band $\rho(v)\ge\delta$, the count of lattice points of radius at most $R$ in a strip of width $2h$ is $O(R(h+1))$ for $0<h\le2R$, by thickening with unit lattice squares. Summing the reciprocal-distance bound on dyadic strips gives $O(R(\log(R/\delta)+\delta^{-1})/X)=o(1)$.

For $\rho(v)<\delta$, rational-slope lines have no nonresonant points when $\delta$ is sufficiently small. On an irrational line of slope $\alpha$ and algebraic degree $D\ge2$, Liouville's elementary polynomial bound gives $\|h\alpha\|_{\mathbb R/\mathbb Z}\gg_\alpha h^{-(D-1)}$ for integers $h\ge1$. Put $H=\lfloor\delta^{-1/(2(D-1))}\rfloor$. Two points in the thin strip with distinct horizontal coordinates at distance at most $H$ would have $\|(a-a')\alpha\|_{\mathbb R/\mathbb Z}=O_\alpha(\delta)$, impossible for sufficiently small $\delta$. Two points with equal horizontal coordinates are also impossible for small $\delta$. There are no nonzero points of radius at most $H$ in the strip, by the same estimate with the origin. Thus in a shell of radius $R'$ there are $O(R'/H+1)$ points, each weighted by at most $1/R'$. Dyadic summation over $H<R'\le R$ gives $O((1+\log R)/H)=o(1)$. This proves the uniform vanishing of the off-axis average over every fixed progression used here.

## The surviving axis and divisibility

The ideals on the real axis are $(b)$ for positive integers $b$ prime to $2d$. Their primary generator is $\chi_4(b)b$, the twist sign is $1$, and $\xi((b))^w=\chi_4(b)$ since $w$ is odd. For each fixed $b$, the incomplete gamma ratios tend to one uniformly on compact sets of $\lambda$, and $b^{\pm2z}\to1$. The passage to the entire axis series is uniform. Here is a tail estimate that also handles complex $\lambda$. The partial sums of $\chi_4(b)\mathbf1_{(b,d)=1}$ are bounded because the function is periodic and odd. The sequence $b^{-1\pm2z}$ beyond $b>D_0$ has total variation and sup norm $O(D_0^{-1+2|\Re z|})$ by integrating its derivative. For $b\le\sqrt{cX}$ the incomplete gamma factors have bounded sup norm and bounded total variation as functions of $b$. For the latter, their derivative in the argument has absolute integral at most $\Gamma(s_w\pm\Re z)/|\Gamma(s_w\pm z)|$, which is bounded. Partial summation therefore gives a uniform $O(D_0^{-1/2})$ tail for large $X$. The remaining part beyond the truncation is exponentially small by the earlier estimate. The limiting single axis sum is
\[
\sum_{(b,2d)=1}\frac{\chi_4(b)}b
=L(1,\chi_4)\prod_{\ell\mid d}\left(1-\frac{\chi_4(\ell)}\ell\right)
=\frac\pi4\cdot\frac{49152}{57715}=C_d.
\]
The factor $e^{-2\lambda}$ belongs to the reflected half. This proves the claimed complex profile. Local uniformity permits differentiation in $\lambda$ by Cauchy's formula, giving the stated second-derivative limit.

For the arithmetic comparison put $t=(w-1)/2$. The central sample with the Katz normalization apart from its $p$-adic period and Euler factor is the algebraic number
\[
V_w=t!q^tP_{t,t+1}=
\left(\frac{f_0}{\Omega_\infty}\right)^w\Gamma(s_w)
\left(\frac{2\pi}{\sqrt{|d_K|}}\right)^t L_w(s_w).
\]
For any fixed good split $p\ge5$, require $2(p-1)p^m\mid B$. Then $p-1\mid t$ and $v_p(t)\ge m$. The two interpolation factors are units for $t>0$, since both subtracted terms have valuation $t$. The total Katz order of at least four, along with the integral exponential expansion in $\log_p x-\log_p y$, gives $v_p(\iota_p V_w)\ge4(m+1)$. Indeed terms of degree $n\ge4$ have valuations at least $n(m+1)-v_p(n!)\ge4(m+1)$ for $p\ge5$. The same algebraic $V_w$ works at each prime. For any finite list of primes and depths, choose a common $B$, then use the positive complex mean to obtain weights in every sufficiently large interval $[X,2X]$ with $L_w(s_w)\ge C_d$. These moving central values coexist with deep $p$-adic divisibility even after all complex endpoint terms have been removed. The calculation leaves $L_1''(1)$ open. [Banwait's interpolation formula](https://arxiv.org/html/2609.08431v1#S6.SS3) · [Two-variable Selmer vanishing](katz-critical-moments.md#selmer-duality-forces-the-mixed-cubic-to-vanish)

There is also an exact local valuation statement. The ordinary anticyclotomic restriction through this central character is nonzero by the positive sign and Agboola–Howard's Corollary 2.1.5. If its expansion in the logarithmic weight exponent $t$ starts with $c_p t^{r_p}$, with $c_p\ne0$ and $r_p\ge4$, then for $v_p(t)$ sufficiently large,
\[
v_p(\iota_p V_{1+2t})=v_p(c_p)+r_p v_p(t).
\]
This follows by factoring the power series at the origin and choosing a disk on which the remaining factor has the valuation of its constant term. The interpolation factors and $p$-adic period are units. Thus nonvanishing of the central samples in a sufficiently deep progression also follows from the one-variable Katz series. The complex averaging calculation supplies their positive mean size and the rescaled derivative profile. [Agboola–Howard, Corollary 2.1.5](https://aif.centre-mersenne.org/item/10.5802/aif.2206.pdf#page=19)

## The full expansion in inverse powers of the logarithm

The same estimates give a power-saving remainder in the average after retaining the exact axis Dirichlet series. Define
\[
D_d(u)=L(u,\chi_4)\prod_{\ell\mid d}(1-\chi_4(\ell)\ell^{-u}),\qquad
z=\lambda/\log X.
\]
There is an $\eta_B>0$ such that, uniformly for bounded complex $\lambda$,
\[
\frac1{|I_B(X)|}\sum_{w\in I_B(X)} L_w(s_w+z)
= D_d(1+2z)
 +e^{-2\lambda}(A/2)^{-2z}\frac{2^{1-2z}-1}{1-2z}\,D_d(1-2z)
 +O_{B,\lambda}(X^{-\eta_B}).
\]
The off-axis strip estimates already give a power saving since the set of algebraic slopes is finite and $H\asymp X^{1/(8(D-1))}$ on each irrational line. On the axis, truncate at $b=X^{1/4}$ using the uniform partial summation bound. For $b\le X^{1/4}$, the complement of $Q_{s_w\pm z}(b^2/A)$ is exponentially small by bounding its defining integral on $[0,b^2/A]$ and using Stirling for its gamma denominator. The two axis halves may therefore be replaced by $D_d(1\pm2z)$ up to $O(X^{-1/8})$. Stirling also gives $R_w(z)= (Aw/2)^{-2z}(1+O(X^{-1}))$ in this range. Averaging this expression is a Riemann sum for the integral of $u^{-2z}$ over $[1,2]$, with error $O_B(X^{-1})$. This proves the formula.

In particular all coefficients of the averaged expansion in $1/\log X$ can be computed from $D_d$ and the stated gamma normalization. Removing the leading axis contribution and taking successive logarithmic rescalings still gives axis data. The fixed-weight complex derivative on $E$ would require a different weighting or a different arithmetic identity.

Phase-weighted averages do recover the other Gaussian rays. The [ray reconstruction](congruent-katz-ray-reconstruction-57715.md) uses their uniform estimates to reconstruct the fixed-weight function near the center and identifies a natural boundary for the factorial-normalized central samples.
