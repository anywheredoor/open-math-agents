# A wider zero exclusion and a finite point-count test for 234446.a1

For the rational curve $E=234446.a1$, put $c=\sqrt{234446}/(2\pi)$ and $\Lambda(s)=c^s\Gamma(s)L(E,s)$. In the squared coordinate $u=(s-1)^2$, the only zeros in $|u|\le11/4$ are $0$ and the real $u_*$ from the earlier isolation, counted with multiplicities. In particular, every other completed zero $s=1+z$ satisfies $\operatorname{Re}z^2<-9/4$. This gives a test for analytic rank four with a finite prime-power sum at each index and an explicit geometric error. [Smaller disk and central multiplicities](mellin-euler-disc-234446.md)

## Directed certificate for the larger disk

The even expansion is $\Lambda(1+\sqrt u)=u(A+uP(u))$, where $A=\Lambda''(1)/2$, $|A|<5\cdot10^{-29}$, and $P$ has positive coefficients. Use $R=11/4$, and let $Q(v)$ be the degree-20 polynomial obtained by rounding the first 21 coefficients of $P(Rv)$ to denominator $10^{12}$. The [directed replay](../mellin_large_disc_234446.py) uses exact modular-form coefficients through 8000 and exact integer or rational enclosures of all quadrature nodes and polynomial reductions. It proves
\[
\min_{|v|=1}|Q(v)|>1/100,\qquad
\sup_{|v|=1}|P(Rv)-Q(v)|<1/1000,
\]
and proves that $Q$ has no zeros in the closed unit disk. The omitted coefficient tail is at most $13\cdot10^6(R/9)^{21}$. Indeed, the positive coefficients give the geometric factor, and the folded Mellin bound $|\Lambda(4)|<4\cdot3!\cdot80^4$ gives $P(9)<13\cdot10^6$ after accounting for $A/9$. [Higher moments and growth bound](mellin-higher-moments-234446.md)

For the quadrature error, scale each coefficient $[u^k]\Lambda(1+\sqrt u)$ by $9^k$. Its integrand along the log-Mellin line is $e^w F(e^w)(3w)^{2k}/(2k)!$, where $F(t)=f(it/\sqrt{234446})$. With $w=x+iy$, $x\ge0$, $|y|<1$ and $t=e^x$, the power series for the exponential bounds the multiplier by $e^{3|w|}\le21t^3$. The Fourier estimate $|F(e^w)|\le 2\cdot321^3e^{-t/320}$ follows from Hasse and the bound $|a_n|\le n^2$ as in the [independent quadrature](mellin-independent-quadrature.md). The horizontal integral is less than $2\cdot10^{20}$, using evenness and the Gamma integral of $t^3e^{-t/320}$. The step-$1/20$ trapezoidal error is therefore at most $4\cdot10^{20}/(e^{40\pi}-1)<10^{-27}$. On the real line the same multiplier is bounded by $t^3$. With both omitted node tails after $w=9$ bounded by $6\int_{8000}^\infty t^3e^{-t/80}dt$, their error is less than $5\cdot10^{-26}$. On retained nodes the Fourier truncation contributes at most $6\cdot10^9 t^4e^{-100t}$ before trapezoidal weights, for a total less than $2\cdot10^{-29}$. All three errors together are below $10^{-24}$ for every coefficient weighted by $9^k$. [Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf)

For the polynomial reduction, let $a$ and $b$ be the real constant and leading coefficients at a step and put $Q^*(v)=v^{\deg Q}Q(1/v)$. The certificate checks $|b|<|a|$ at every step. On the unit circle $|Q^*|=|Q|$, so a positive boundary lower bound for $aQ-bQ^*$ gives one for $Q$ after dividing by $|a|+|b|$. Starting from the final nonzero constant establishes all positive boundary bounds. Rouché then shows at each step that the reduction and the polynomial before it have the same number of roots inside. Both the common integer divisor removed at each step and the boundary margins are tracked exactly. The final comparison is between $vQ(v)$ and $vP(Rv)+A/R$ on the unit circle. Its difference has modulus at most $1/1000+|A|/R$, so exactly one root lies inside. This root is $u_*/R$ from the earlier isolation. Multiplying by the remaining factor $u$ proves the stated squared-zero count. [Lean checks for the boundary estimate and strip geometry](../MellinEulerDisc.lean)

The strip bound $|\operatorname{Re}z|\le1/2$ gives $\operatorname{Re}z^2=2(\operatorname{Re}z)^2-|z^2|<-9/4$ for every other zero. In the Gaussian formula this improves the remote error to $300e^{-9T/4}$ for $T\ge1$. To see the constant, use the previous bound $\sum_{\{\pm z\}}(1+(\operatorname{Im}z)^2)^{-1}<22$, then bound one factor $e^{\operatorname{Re}z^2}$ by $e^{1/4}e^{-(\operatorname{Im}z)^2}$. [Gaussian formula and summable zero weights](mellin-gaussian-product-234446.md)

## A compactly supported prime sum

Use the even entire kernel $W(z)=(\sinh(2z)/(2z))^2$ with $W(0)=1$. For each integer $m\ge3$, let $g_m$ be the density of a sum of $2m$ independent variables uniform on $[-2,2]$. Its two-sided Laplace transform is $W(z)^m$, and its support is $[-4m,4m]$. For concreteness, convolution gives
\[
g_m(a)=\frac{\sum_{j=0}^{2m}(-1)^j\binom{2m}{j}(a+4m-4j)_+^{2m-1}}
{4^{2m}(2m-1)!}.
\]
For a good prime $p$, put $t_{p,k}=\alpha_p^k+\beta_p^k$ from its local inverse roots. It is computed as $t_{p,0}=2$, $t_{p,1}=a_p=p+1-\#E(\mathbb F_p)$ and $t_{p,k+2}=a_p t_{p,k+1}-p t_{p,k}$. For the two multiplicative bad primes use $t_{p,k}=a_p^k$ for $k\ge1$. Define
\[
\begin{split}
\mathcal F_m={}&(\log c-\gamma)g_m(0)
+\int_0^\infty\frac{g_m(0)-g_m(t)}{e^t-1}\,dt\\
&-\sum_{p^k\le e^{4m}}\frac{t_{p,k}\log p}{p^k}g_m(k\log p).
\end{split}
\]
The integral uses only the kernel. Its tail after $4m$ is $-g_m(0)\log(1-e^{-4m})$. The response to the zeros is
\[
\mathcal F_m=1+W(\sqrt{u_*})^m+\varepsilon_m,
\qquad |\varepsilon_m|<22(5/22)^{m-1}.
\]

For the explicit formula, integrate $W(z)^m H(z)$ up the line $\operatorname{Re}z=1$ with measure $dz/(2\pi i)$, where $H(z)=\Lambda'(1+z)/\Lambda(1+z)$. The integral of each prime-power term is the density at $k\log p$ by Laplace inversion. Absolute convergence of the Euler derivative on this line justifies interchange. For the Gamma term use $\psi(1+z)=-\gamma+\int_0^\infty(1-e^{-zt})/(e^t-1)\,dt$. On this line the numerator is bounded by $\min(t|z|,2)$, permitting interchange with the decaying kernel. This gives the displayed $\mathcal F_m$. On the zero side, the paired Hadamard logarithmic derivative in the Gaussian proof has termwise absolute sum $O(1+|z|^3)$ on this line, whereas $W(z)^m$ is $O((1+|z|)^{-2m})$. Thus one can shift each rational summand to the line $\operatorname{Re}z=-1$ with vanished horizontal sides. Oddness of the rational terms and evenness of the kernel give half the residues, namely $r/2+\sum_{\{\pm z\}} W(z)^m$. This derivation allows zeros throughout the critical strip. The same general explicit-formula method with a triangular density is used in the classical rank tests. [Bober, Conditionally bounding analytic ranks of elliptic curves](https://msp.org/obs/2013/1-1/obs-v1-n1-p07-s.pdf)

For an excluded zero $z=x+iy$, one has
\[
|W(z)|=\frac{\sinh^2(2x)+\sin^2(2y)}{4|z^2|}<\frac{5}{22},\qquad
|W(z)|\le\frac{1}{1+y^2}.
\]
The numerator is less than $5/2$ since $|2x|\le1$ and $\sinh 1<6/5$ by its factorial series. The first bound uses $|z^2|>11/4$, and the second uses $y^2\le|z^2|$. Taking $m-1$ factors from one bound and the last factor from the other gives the claimed sum of excluded contributions. The central cluster gives $1+W(\sqrt{u_*})^m$, with the value two when $u_*=0$. [Lean checks for the two kernel bounds](../MellinEulerDisc.lean)

For $|u|\le1/100$ and real $u$, $W(\sqrt u)-1$ has the sign of $u$ and magnitude at least $|u|$. For $u\ge0$, this follows from the positive Taylor coefficients and the term $4u/3$. For $u=-v<0$, expand $W(i\sqrt v)=(1-\cos(4\sqrt v))/(8v)$ to obtain the upper bound $1-(4/3)v+(32/45)v^2$ by the alternating series. In both cases $W(\sqrt u)>0$. Consequently the rank comparison for this curve is equivalent to having $|\mathcal F_m-2|\le22(5/22)^{m-1}$ along any unbounded set of indices. If $u_*\ne0$, a finite certified violation must occur once $44(5/22)^{m-1}<|u_*|$, and the sign of $\mathcal F_m-2$ at such a violation is the sign of $u_*$. The prime cutoff for this test is polynomial in $1/|u_*|$ at that threshold. Exact central vanishing still requires signed control across unbounded indices or another exact identity.
