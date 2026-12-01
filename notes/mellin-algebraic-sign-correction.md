# A central-order sign test using weight-two modular forms

Let $E/\mathbb Q$ have conductor $N$, newform $f$, and root number $(-1)^\epsilon$. Write $H(z)=\Lambda(E,1+z)$, $r=\operatorname{ord}_{z=0}H$, and fix any certified integer upper bound $B\ge r$. There is an explicit family of rational weight-two cusp forms, each obtained by adding and dilating forms at finite levels, for which the minimum number of sign changes along the normalized positive imaginary ray is exactly $(r-\epsilon)/2$. Each individual count is algebraic. This removes the positive-real-zero contribution in the Left to Solve sign-change proposal while retaining weight two. The lower bound in terms of Mordell–Weil rank remains a separate question. [Left to Solve proposal](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD) · [A finite upper bound for $r$](universal-rank-prime-sums.md#a-direct-mellin-certificate-with-a-linear-cutoff)

## A correction whose central vanishing is known

For a form $h$ based at level $M$, use the real kernel $G_{h,M}(u)=e^u h(ie^u/\sqrt M)$. Its bilateral Laplace transform is the completed Mellin transform at $1+z$. Put $M=64N$ and use $f(8\tau)$ at level $M$, which gives the original kernel without a scalar. Let
\[
f_0(\tau)=\eta(4\tau)^2\eta(8\tau)^2,\qquad
j(\tau)=f_0(\tau)+(M/32)f_0((M/32)\tau).
\]
The level-32 form $f_0$ has leading coefficient one and is strictly positive on the imaginary axis by the eta product. The eta transformation gives $f_0(i/(32y))=32y^2 f_0(iy)$ for $y>0$. Thus $G_{f_0,32}$ is even and $J=G_{j,M}$ is the positive even kernel
\[
J(u)=\rho\bigl(G_{f_0,32}(u-\log\rho)+G_{f_0,32}(u+\log\rho)\bigr),
\qquad \rho=\sqrt{M/32}.
\]
Both summands defining $j$ are at level $M$ since the dilation $M/32$ is integral. [The level-32 eta product, Li–Long–Tu](https://emis.de/ft/24022#page=2) · [Eta transformation](https://dlmf.nist.gov/23.18)

Let $a=\log 2$ and $D_a J(u)=J(u-a)-J(u+a)$. Choose $k>B$ with $k\equiv\epsilon\pmod 2$. Then $P=D_a^k J$ has the same parity as the elliptic kernel and transform
\[
R(z)=(e^{az}-e^{-az})^k\widehat J(z).
\]
It has central order exactly $k$, since $\widehat J(0)>0$. It is strictly positive at every real $z>0$. Furthermore $H(z)/R(z)\to0$ as $z\to+\infty$. To see this write $c_L=\sqrt L/(2\pi)$. With the common gamma factor $\Gamma(1+z)$, $H(z)\sim c_N^{1+z}\Gamma(1+z)$ and $\widehat J(z)\sim c_M^{1+z}\Gamma(1+z)$ by absolute Euler convergence, using the first Fourier coefficient of each newform. The largest exponential in the difference multiplier is $2^{kz}$. Thus $R$ dominates $H$ there. [Lean proof of order preservation](../MellinOldformCorrection.lean)

For $C\in\mathbb Q$ use $g_C=G_{f,N}+CP$. Its transform $H+CR$ has order $r$ for every $C$. Let $s_0\in\{-1,1\}$ be the sign of the first nonzero real Taylor coefficient of $H$. On a sufficiently small positive interval $s_0H$ is positive. On the remaining positive ray $|H/R|$ is bounded. Choose $C$ of sign $s_0$ with magnitude above that bound. Then $s_0(H+CR)>0$ everywhere on the positive real axis. For this choice $s_0g_C$ is eventually positive as $u\to+\infty$. In the binomial expansion of $P$, the term $J(u-ka)$ has coefficient one and its first Fourier term has exponential rate $2^{-k}(2\pi/\sqrt M)$ in $e^u$. Every other term of $P$ decays faster, as does $G_{f,N}$. This also shows the fixed tail sign directly from the Fourier series.

## Attainment of the minimum

Allow all kernels $g_C$ above and all finite sums of their translates with positive rational weights, equal for opposite shifts in $\log\mathbb Q_{>0}$. The sum of translates multiplies the Laplace transform by an even exponential polynomial with positive constant term. Each resulting kernel is nonzero, has parity $\epsilon$, and has vanishing moments of degrees $\epsilon,\epsilon+2,\ldots,r-2$ on $u>0$. A kernel with $b$ sign changes at $u_1,\ldots,u_b>0$ has a nonzero integral against $u^\epsilon\prod_i(u^2-u_i^2)$, since their product has a fixed sign and is nonzero on an interval. Thus $b\ge(r-\epsilon)/2$. These kernels decay doubly exponentially at both ends, and each has a fixed nonzero sign for large positive $u$, from the first nonzero Fourier coefficient of its rational cusp form.

For the choice of $C$ with a positive transformed ray after multiplication by $s_0$, denote the signed kernel by $g$. Convolve $g$ with a wide Gaussian. Its sign at $x$ is the sign of
\[
H_T\bigl(x/(2T)\bigr),\qquad H_T(z)=\int_{\mathbb R}e^{zu-u^2/(4T)} g(u)\,du.
\]
The transforms $H_T$ converge locally uniformly to $s_0(H+CR)$ by the cusp decay. Uniformly for $T\ge1$ they are positive for all sufficiently large positive $z$. Indeed, the negative contribution on the positive half-line is bounded by a constant times $e^{bz}$ if $g(u)>0$ for $u>b$. On the negative half-line its absolute value is bounded by $\|g\|_1$. A positive integral on $[b+1,b+2]$ dominates both bounds. Local uniform convergence handles the compact positive segment away from zero.

If $c>0$ is the first nonzero Taylor coefficient of the signed transform, the vanishing moments give, locally uniformly in $w$,
\[
T^{r/2} H_T(w/\sqrt T)\longrightarrow c\,2^{-r}\mathcal H_r(w),
\]
where $\exp(2wt-t^2)=\sum_{j\ge0}\mathcal H_j(w)t^j/j!$. This follows by expanding $\exp(wu/\sqrt T-u^2/(4T))$ through order $r$ in $u/\sqrt T$ and applying dominated convergence to the remainder. The $r$ Hermite zeros are simple and real. Rouché on small disks around them gives $r$ simple real zeros of the scaled transform by conjugation symmetry. Rouché on a small fixed disk about zero in the original $z$ variable shows that these exhaust its zeros there. For odd $r$ one is at zero by parity. The Gaussian convolution therefore has precisely $(r-\epsilon)/2$ sign changes on $x>0$ for all sufficiently large $T$. [Previous Gaussian argument with a squared transform](universal-rank-prime-sums.md#a-sign-change-characterization-with-only-the-central-order)

For one such $T$, truncate the Gaussian integral to translations of magnitude at most $A$. The truncation converges in $C^1$ on compact intervals. For $x$ with $x/(2T)$ sufficiently large and $x\le A+b$, the comparison with $[b+1,b+2]$ still holds, since this interval lies inside $[x-A,x+A]$ as soon as $A\ge b+2$. For $x>A+b$ the integrand samples only the positive tail. Thus sufficiently late truncation preserves the sign count on the whole positive ray. Approximate the truncated integral in $C^1$ on a compact interval containing $[0,A+b]$ by symmetric finite sums with shifts in $\log\mathbb Q_{>0}$ and positive rational weights. At the simple positive zeros, $C^1$ closeness preserves a single crossing. At zero the even kernel is nonzero, and the odd kernel has a simple zero fixed by parity, so the approximation adds no positive crossings there. Past $A+b$ all the summands sample the positive tail. The finite sum attains the lower bound. The dense set of shifts can also be restricted to positive rational numbers whose numerators and denominators are prime to any prescribed prime.

## Algebraic sign counts

The initial kernels and all the finite sums above correspond to rational weight-two cusp forms. To see this, gather all dilations $v$ (positive rational numbers) of the level-$M$ forms used in the construction. Choose an integer $D$ so that $Dv$ and $D/v$ are integral for every $v$. At level $L=MD^2$ the term $v e^u h(iv e^u/\sqrt M)$ is $e^u v h(Dv\,i e^u/\sqrt L)$. Since $MDv\mid L$, each such summand belongs to the same weight-two space at level $L$. This also treats the earlier finite differences. Multiplication by $e^u$ does not affect signs of the resulting form $\Phi$.

There is a finite sign test without computing a complex derivative. Work on the modular curve for $\Gamma_0(L)\cap\Gamma(2)$ over the Legendre parameter $x=\lambda(\tau)$. For $\tau=iy$ with $y>0$, $\lambda(iy)$ decreases strictly from $1$ to $0$, as follows by inverting the ratio of the two complete elliptic integrals. The factor $\lambda'(iy)/(2\pi i)$ is strictly positive. The function
\[
A(\tau)=\frac{2\pi i\,\Phi(\tau)}{\lambda'(\tau)}
\]
is the ratio of two algebraic differentials, and is algebraic over $\mathbb Q(x)$. Its sign on the imaginary axis is the sign of $\Phi$. The interval in question is $0<x<\lambda(i/\sqrt L)$, with algebraic upper endpoint by complex multiplication. The real branch is determined by its expansion at $x=0$, obtained from the Fourier series at the infinity cusp using $\lambda=16q^{1/2}+\cdots$. [Jacobi inversion](https://dlmf.nist.gov/20.9) · [Algebraicity of modular lambda at CM points](https://arxiv.org/abs/1110.6489)

For effectivity, the map to $X(2)$ is unramified off the cusps. The numerator of $A$ is holomorphic as a differential and the possible poles of the quotient are therefore bounded by the ramification orders of $\lambda$ at the cusps over $0$ and $1$. The degree of the finite map gives a bound for the degree of those poles, and also for those of $\lambda$. Thus a putative polynomial relation in $\lambda$ and $A$ is verified by computing sufficiently many coefficients at one cusp to exceed the sum of its possible pole orders. A search for such a relation terminates by algebraic dependence and rational linear algebra. Real root isolation and branch tracing on the normalization of its plane curve then decide signs on the indicated interval, including at zeros of even order. The real branch has no ramification anywhere inside the open interval. The cusp expansion distinguishes it from any other distinct algebraic germ. This makes each count a finite certificate even though the attained level and the coefficients can be large. [Computation of modular equations](https://doi.org/10.1007/s11139-025-01310-4)

## Keeping the original level before smoothing at 57715

Take the target $E_d:y^2=x^3-d^2x$ with $d=57715=5\cdot7\cdot17\cdot97$, conductor $32d^2$, $r\in\{2,4\}$ and $\epsilon=0$. An order-six correction at the original level is given by
\[
R_d(z)=(97^z+97^{-z})\prod_{q\in\{5,7,17\}}(q^z+q^{-z}-2)\,\Lambda(E_1,1+z).
\]
Every term is $b_t t^z\Lambda(E_1,1+z)$ with $t=97^{\pm1}5^i7^j17^k$ for $i,j,k\in\{-1,0,1\}$. Its form at level $32d^2$ is $b_t f_0((d/t)\tau)/t$, since its kernel is $b_tG_{f_0,32}(u-\log t)$. The integer $d/t$ divides $d^2$. The largest $t=d$ has coefficient one. Therefore $R_d(z)>0$ on $z>0$ and $H(z)/R_d(z)\to d$ as $z\to+\infty$. At positive infinity on the kernel side the sum has leading Fourier coefficient $1/d$ at the same exponential rate as the target. Choosing $|C|>d$ as well as the earlier ray bound gives the required tail sign for the signed correction. The proof of the minimum then gives one crossing in the order-two alternative and two in the order-four alternative. [Known alternatives for the complex order](congruent-rank-four-57715.md)

The same initial correction preserves the target's exact cyclotomic order four at $13$. For a prime-to-$13$ integer $D_0$, the weight-two form $D_0 h(D_0\tau)$ has symbol at $a/13^n$ equal to the symbol of $h$ at $D_0 a/13^n$, by substitution in the path integral. Its principal measure is therefore multiplied by $[\langle D_0\rangle]^{-1}$ using the convention of summing the character against the symbols. Ordinary stabilization commutes with these prime-to-$13$ dilations. In the correction this gives, on the level-32 eigenspace,
\[
\frac{[\langle d\rangle]^{-1}}d
\bigl([\langle97\rangle]+[\langle97\rangle]^{-1}\bigr)
\prod_{q\in\{5,7,17\}}\bigl([\langle q\rangle]+[\langle q\rangle]^{-1}-2\bigr)\,\mu_{E_1}.
\]
Here $\mu_{E_1}$ is the ordinary measure in its period normalization. Its central value is a $13$-adic unit since $L(E_1,1)/\Omega_{E_1}=1/8$ for the total real period, and its ordinary root is $6\bmod13$. Each parenthesis of the product is $(X-1)^2/X$ at $X=[\langle q\rangle]$. For $q=5,7,17$, the residues of $q^{12}$ modulo $169$ are $14,118,118$, so each $X-1$ has a unit first coefficient in the coordinate $T=[1+13]-1$. Thus the correction has exact order six. The two ordinary eigenspaces can be stabilized and period-normalized separately, with linear superposition. Equivalently one may use a common period over a $13$-adic coefficient field since the two CM periods differ by an algebraic factor. Prime-to-$13$ rational shifts for the smoothing preserve the fourth order as well. Their effect is an Iwasawa factor whose constant term is a positive rational number, with an additional nonzero group-like factor from clearing denominators. [Fermat quotients and central-order helper in Lean](../MellinOldformCorrection.lean) · [Exact fourth cyclotomic order and period normalizations](congruent-cyclotomic-jet-57715.md)

For this curve the outstanding comparison is an algebraic lower bound of two sign changes throughout this explicit class of cusp forms. A single certified member of the class with one crossing would give a counterexample to the rank equality. In a broader mixed space, exact fourth ordinary order at one prime does not force the two-crossing bound. An explicit control at \(13\) has complex order two, and the cancellation disappears at a prime where the ordinary Euler factors agree. [The ordinary sign obstruction](mellin-ordinary-sign-obstruction.md)
