# Finite positivity tests and the prime weights for 234446.a1

The rank-four comparison for this curve is equivalent to positivity of an explicit sequence of real $2\times2$ matrices. Each matrix uses two successive logarithmic-derivative coefficients from the Euler-product point $s=2$. The prime contribution to the difference has one sign change as a function of the prime-power size. Absolute-value estimates across primes cannot prove the required positivity, a fact that follows already from the Rankin–Selberg pole.

## Two-coordinate tests

Use the [isolated zero cluster](mellin-euler-disc-234446.md) and its notation $S_n=1+\lambda^n+e_n$, $|e_n|\le10^{17}(4/5)^{n-1}$, where $\lambda=(1-u_*)^{-1}>99/100$. The equality $\lambda=1$ is equivalent to $\Lambda''(1)=0$. For $m\ge0$ put
$$
b_m=(9/8)^m(S_{m+2}-S_{m+1}),\qquad
T_m=\begin{pmatrix}10^{18}&b_m\\b_m&10^{18}\end{pmatrix}.
$$
Then
$$
b_m=(\lambda-1)\lambda((9/8)\lambda)^m+\eta_m,\qquad
|\eta_m|\le(9/5)\cdot10^{17}(9/10)^m.
$$
If $\Lambda''(1)=0$, all $T_m$ are positive definite, with eigenvalues at least $8\cdot10^{17}$. If $\Lambda''(1)\ne0$, the first term diverges in absolute value because $(9/8)\lambda>1$. The vector $(1,-1)$ detects the case $\lambda>1$ and $(1,1)$ detects $\lambda<1$. Thus all the matrices are positive semidefinite exactly when the analytic rank is four. Positivity on any unbounded set of indices also suffices. Lean checks the algebraic positivity equivalence and the geometric-growth implication. [Lean verification](../MellinEulerDisc.lean)

For any nonzero split, a negative direction is guaranteed as soon as $(|\lambda-1|\lambda)((9/8)\lambda)^m>10^{18}+2\cdot10^{17}$. No lower bound on the unknown $|\lambda-1|$ is used. This gives a finite witness to analytic rank two whenever that alternative holds.

## Exact weights for every prime power

Let $s(v)=1+\sqrt{1-v}$, and let $t_{\ell,k}$ be the sum of the $k$th powers of the local reciprocal roots of the Euler polynomial, with zero roots added to make two roots. The $\ell^k$ contribution to $S_{m+1}$ is
$$
-t_{\ell,k}(\log\ell)\,\ell^{-2k}P_m(k\log\ell),\qquad
P_m(a)=\frac1{2^{m+1}m!}\sum_{j=0}^m
\frac{(m+j)!}{j!(m-j)!\,2^j}\,a^{m-j}.
$$
Indeed, $-L'/L(s)$ has the Euler contribution $t_{\ell,k}\log\ell\,\ell^{-ks}$ and $f'(1-v)/f(1-v)$ introduces the chain factor $1/(2\sqrt{1-v})$. The exact coefficient identity is
$$
e^{-a}P_m(a)
=[v^m]\frac{e^{-a\sqrt{1-v}}}{2\sqrt{1-v}}
=\frac1{2\sqrt\pi\,m!}\int_0^\infty
t^{m-1/2}e^{-t-a^2/(4t)}\,dt.
$$
The integral follows by scaling the order-$1/2$ Gaussian–Bessel integral and expanding $e^{vt}$ near zero. The half-integer Bessel formula evaluates it as the displayed polynomial. The expansion and the prime-power sum are absolutely convergent in a neighborhood of $v=0$. [DLMF integral formula](https://dlmf.nist.gov/10.32.E10) · [DLMF half-integer formulas](https://dlmf.nist.gov/10.49#ii)

This formula gives a fixed-index error bound tending to zero at the stronger rate $X^{-1/2}$ times a polynomial in $\log X$. For $a\ge1$, positivity of the polynomial coefficients gives $P_m(a)\le P_m(1)a^m\le(e/2)a^m$. The last inequality follows from the integral, since $e^{-1}P_m(1)$ is at most its value at $a=0$, which is $\binom{2m}{m}/(2\cdot4^m)\le1/2$. For an integer $X\ge\max(3,e^{2(m+1)/3})$, Hasse and the inequality $k^m\le 2^{m(k-1)}$ then bound the total contribution from $\ell>X$ by
$$
6\int_X^\infty (\log t)^{m+1}t^{-3/2}\,dt
=6\cdot2^{m+2}(m+1)!X^{-1/2}
 \sum_{j=0}^{m+1}\frac{(\log X/2)^j}{j!}.
$$
The geometric sum over $k$ is bounded by $2\ell^{-3/2}$ under this cutoff, and the integrand decreases on $[X,\infty)$. Applying the bound at the two adjacent indices gives an explicit cutoff error for each matrix.

## Where the successive prime weights change sign

The weight for $S_{m+2}-S_{m+1}$ uses $P_{m+1}(a)-P_m(a)$. It changes from negative to positive exactly once for $a>0$. Write $I_m(a)$ for the integral in the coefficient identity. With respect to the probability density proportional to $t^{m-1/2}e^{-t-a^2/(4t)}$, the ratio $R_m=I_{m+1}/I_m$ is the mean of $t$. For $a>0$ its derivative is
$$
R'_m(a)=\frac a2\bigl(\mathbb E[t]\mathbb E[1/t]-1\bigr)>0
$$
by strict Cauchy–Schwarz. Its limit at zero is $m+1/2$. Integration by parts gives $I_{m+1}=(m+1/2)I_m+(a^2/4)I_{m-1}$. Strict log-convexity gives $I_m/I_{m-1}<I_{m+1}/I_m$, which in this recurrence forces $R_m$ to grow unboundedly. The unique crossover $a_m$ satisfies $R_m(a_m)=m+1$. For $m\ge1$ one obtains
$$
a_m^2=2I_m(a_m)/I_{m-1}(a_m),\qquad
2m-1<a_m^2<2(m+1).
$$
The lower bound comes from the recurrence at $m-1$ and the upper bound from strict log-convexity. The case $m=0$ gives $a_0=1$ directly. Thus the sign of the raw weight for a prime power reverses at $\log(\ell^k)=a_m$, near $\sqrt{2m}$. Lean checks the two-sided bounds from the recurrence and log-convexity. [Lean verification](../MellinEulerDisc.lean)

## The absolute prime sum has a closer singularity

Take just the $k=1$ terms at good primes, replace $a_\ell$ by $|a_\ell|$, and call the resulting positive coefficients $C_m$. Their generating function is
$$
C(v)=\sum_{m\ge0}C_m v^m
=\frac1{2\sqrt{1-v}}\sum_{\ell\nmid N}|a_\ell|(\log\ell)\,
\ell^{-(1+\sqrt{1-v})}.
$$
Its Taylor radius is exactly $3/4$. For $|v|<3/4$ absolute convergence follows from $\operatorname{Re}\sqrt{1-v}>1/2$. At the real point $v=3/4$ the prime sum diverges. In fact the simple pole at one of the unitary Rankin–Selberg self-convolution gives divergence of $\sum (a_\ell^2/\ell)(\log\ell)/\ell$. Its prime-power terms from exponent two onward are absolutely bounded near one. Hasse gives $a_\ell^2/\ell\le 2|a_\ell|/\sqrt\ell$, proving the asserted divergence. The function increases without bound as $v$ approaches $3/4$ from below. [Jacquet–Piatetski-Shapiro–Shalika, Rankin–Selberg convolutions](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf)

The difference generating function is $((1-v)C(v)-C_0)/v$, so it has the same radius. The absolute sum of the unscaled good-prime contributions to the difference is bounded below by $|C_{m+1}-C_m|$ and above by $C_{m+1}+C_m$. Both bounds have limsup $m$th-root $4/3$, by the two radii and positivity of $C_m$. After rescaling, the absolute sum therefore has limsup $m$th-root exactly $(9/8)(4/3)=3/2$. This is incompatible with proving the required uniform bound by summing absolute local estimates. A proof of the positivity tests needs signed cancellation across primes. That cancellation and the exact central vanishing remain open.

## The limit test can use the good-prime traces alone

There is also a test using the signed $k=1$ terms alone. Define
$$
U_n=-\sum_{\ell\nmid N} a_\ell(\log\ell)\ell^{-2}P_{n-1}(\log\ell)
\qquad(n\ge1).
$$
The higher prime powers, bad primes, Gamma and conductor contribute
$$
S_n-U_n=\frac14+O(n^{-1/2}).
$$
Consequently $U_n$ tends to $7/4$ when $A=0$, tends to $3/4$ when $A>0$, and tends to $+\infty$ when $A<0$. The test $U_n\to7/4$ involves only the good-prime point counts and the positive rational polynomials $P_m$.

To see the correction, for $\operatorname{Re}s>1$ put
$$
B_2(s)=\sum_{\ell\nmid N}(a_\ell^2-2\ell)(\log\ell)\ell^{-2s}.
$$
With $w=2s-1$, this is the first prime term of the normalized Rankin–Selberg logarithmic derivative minus twice the first prime term of the zeta logarithmic derivative, using the convention $-L'/L$. The remaining terms of both derivatives converge absolutely near $w=1$. The two simple poles imply
$$
B_2(s)=-\frac1{2(s-1)}+H_2(s)
$$
with $H_2$ analytic near $s=1$. The good-prime terms with exponent at least three are absolutely analytic for $\operatorname{Re}s>5/6$ by Hasse. The finitely many bad factors are regular near $s=1$ and the Gamma term is analytic there. [Rankin–Selberg convolutions and their pole](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf)

Write $u=1-v$ and pick the principal square root in $|v|<1$. The contribution of everything except $U_n$ is the coefficient of $v^{n-1}$ in a function with local expansion
$$
\frac1{4u}+\frac{c_0}{\sqrt u}+c_1+O(\sqrt u)
$$
near $v=1$, with a convergent Puiseux expansion there. Away from $v=1$ it extends analytically across $|v|=1$, because $\operatorname{Re}(1+\sqrt{1-v})>1$ at the other boundary points. Subtract the first two displayed terms. The remainder is continuous on the closed disk, with boundary angular derivative bounded near $v=1$ by a constant times $|1-v|^{-1/2}$. Its boundary function is absolutely continuous and integration by parts gives Fourier coefficients $O(1/n)$. The term $c_0/\sqrt u$ contributes $O(n^{-1/2})$ by the central binomial coefficient. This gives the correction and the three signed limits.
