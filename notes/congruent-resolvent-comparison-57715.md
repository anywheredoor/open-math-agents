# Resolvents and a common logarithmic integral

Use $E:y^2=x^3-57715^2x$, $h=84$ and the signed Newton differences from the common progression. Write $D_{m,\infty}$ for the differences of $L(E,1+hj)$ and $D_{m,p}$ for the differences of the normalized ordinary values $F_p(j)$ at $p=13,29$. In both cases $D_0=0$. Define $\mathcal D_\bullet(z)=\sum_{m\ge0}D_{m,\bullet}z^m$. The known rapid decay of the complex differences gives a smooth function on the closed unit disk, holomorphic inside. In the local ordinary realization $v_p(D_{m,p})\ge m-O(1)$ and the resolvent is analytic on $|z|_p<p$. [Newton differences and normalizations](congruent-polylogarithm-progression-57715.md#the-same-newton-coefficients-in-both-realizations)

## Real and ordinary resolvents

For $j\ge1$, $L(E,1+hj)=\sum_{n\ge1}a_n/n^{1+hj}$ absolutely. Since the $j=0$ sample is zero, the binomial sum gives $D_{m,\infty}=\sum_{n\ge1}(a_n/n)((1-n^{-h})^m-1)$. On $|z|<1$ summing in $m$ is justified by $|(1-n^{-h})^m-1|\le m n^{-h}$. The result is
\[
\mathcal D_\infty(z)=-\frac{z}{1-z}
\sum_{n\ge1}\frac{a_n}{n((1-z)n^h+z)}.
\]
This extends meromorphically to $\mathbb C\setminus\{1\}$ by normal convergence away from the individual poles. For each $n>1$ with $a_n\ne0$, the point $z_n=n^h/(n^h-1)$ is a simple pole with residue $-a_n/[n(1-n^{-h})]$. These poles are distinct. Since $a_3=0$ by reduction of the curve at $3$, the Hecke recurrence gives $a_{3^{2k}}=(-3)^k$. Thus there are infinitely many poles accumulating at $1$. In particular the Taylor series at zero satisfies no nonzero homogeneous linear differential equation with polynomial coefficients, since solutions of such an equation have no poles at ordinary points of the equation. Smoothness at the real endpoint uses signed cancellation and is compatible with this failure of holomorphic extension. [Original unit-step resolvent](congruent-mixed-log-periods-57715.md#a-single-parameter-resolvent-of-the-logarithmic-convolution) · [Lean rational term identity](../CongruentLogPeriods.lean)

For $p=13,29$, the corresponding analytic formula in the Bannai–Kings convention is
\[
\mathcal D_p(z)=\int_{\mathbb Z_p^\times}\frac{w}{1-z(1-w^h)}\,d\mu^1(w),\qquad |z|_p<p.
\]
Here $w^h\equiv1\pmod p$ and the geometric series converges uniformly on every smaller closed disk. In particular $\mathcal D_p$ is analytic through $z=1$. These are two resolvents for the same Newton summation. Their scalar inputs and local endpoint behavior differ. [Katz measure in this convention](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B25/pdf/B25_001.pdf#page=18)

The values at that endpoint already distinguish them. On a supported Gaussian frequency set $\lambda=(|k|^2/2)^h$ and $\vartheta=1-\lambda^{-1}$. The $r$-th derivative in $z$ of the complex resolvent at $1$ has spectral multiplier $r!\vartheta^r/(1-\vartheta)^{r+1}=r!\lambda(\lambda-1)^r$. To justify it, sum the differentiated geometric series as a distribution using the polynomial bound $O_r(\lambda^{r+1})$, and use the local rapid convergence around the spatial origin from summation by parts to identify its evaluation. This polynomial in $D^h$ has no constant term, so its application to $U$ vanishes near the origin: $DU$ is supported on the signed torsion divisor. Equivalently the powers of $D$ in this formula give the trivial zeros $L(E,1-hj)$ with $j\ge1$. Thus $\mathcal D_\infty^{(r)}(1)=0$ for every $r\ge0$. On the ordinary side the value at $1$ is $F_p(-1)$, which is nonzero because the cyclotomic series is $T^4$ times a unit and $s=-1$ gives $T=(1+p)^{\mp h}-1\ne0$. [Local summation by parts](congruent-mixed-log-periods-57715.md#convergent-newton-series-at-the-center) · [Exact ordinary order on the progression](congruent-polylogarithm-progression-57715.md#hodge-and-syntomic-regulators-at-fixed-hecke-character)

Deleting the two Euler factors at $13$ and $29$ in the complex series does not change the zero question. The new second derivative is $L''(E,1)$ times $\prod_{p\in\{13,29\}}\#E(\mathbb F_p)/p$, since both lower derivatives vanish. In its resolvent formula only $n$ prime to $13\cdot29$ occur. This puts all individual poles outside $|z|_p<p$, because $n^h\equiv1\pmod p$. It still gives no termwise ordinary resolvent on the closed unit disk. Indeed for every $z\in\mathbb Z_p\setminus\{0,1\}$ the denominator $(1-z)n^h+z$ is a unit. Along $n=3^{2k}$, $a_n/n$ is also a unit. The summands in that local absolute value therefore fail to tend to zero even after the Euler deletion. A (p)-adic summation rule would have to use cancellations across indices.

Even taking subsequences of the finite Euler-depleted sums leaves the ordinary second derivative ambiguous. For a cutoff $N$ put
\[
\nu_{N,p}=\sum_{\substack{n\le N\\(n,13\cdot29)=1}}\frac{a_n}{n}(\delta_n-\delta_1)
\qquad(p=13,29).
\]
Each measure has integral values on clopen sets and exact zero mass. In the real absolute value the finite Mellin transforms of these centered measures converge locally uniformly near $s=0$ to $L^{(13,29)}(E,1+hs)$. Indeed the standard cusp-form summatory bound $\sum_{n\le X}a_n=O_{E,\varepsilon}(X^{5/6+\varepsilon})$ also holds after deleting the two Euler factors, by finite linear combinations of dilations. Partial summation gives local uniform Dirichlet convergence near $1$. The subtracted mass tends to $L^{(13,29)}(E,1)=0$.

For each fixed $p$, the values of the measures on clopen residue classes lie in a countable product of compact copies of $\mathbb Z_p$. Along a joint subsequence they converge on every clopen class at both primes, and the integral bound then gives convergence against continuous functions. Take $N_r=3^{2k_r}$ with $k_r=1+h(13\cdot29)^r$, and take such a joint subsequence for the cutoffs $N_r-1$. At either prime $N_r\to9$ and $a_{N_r}/N_r=(-1/3)^{k_r}\to-1/3$ because $k_r-1$ kills the Teichmüller components and tends to zero in $\mathbb Z_p$. Therefore the cutoffs $N_r$ have a second limiting measure differing by exactly $-(\delta_9-\delta_1)/3$. Both choices have the same real limit and both enforce exact central value zero. The ordinary second derivatives of their Mellin transforms against $w^{-hs}$ differ by $-h^2(\log_p 9)^2/3\ne0$ at both primes. The logarithm is nonzero since the rational $p$-unit $9$ is no root of unity. Common Dirichlet coefficients and zero mass therefore do not select the ordinary Katz limit. [Chandrasekharan–Narasimhan summatory bound, Theorem 4.1](https://doi.org/10.2307/1970267)

## A logarithmic endpoint functional

The same logarithmic integration formula applies to each suitable resolvent. For $m\ge1$ the real value is
\[
\int_0^1 z^{m-1}\log\!left(\frac{z}{1-z}\right)dz=\frac{H_{m-1}}m.
\]
For the term with $\log z$, integrate by parts against $z^m/m$ to get $-1/m^2$. For the term with $\log(1-z)$ use $(z^m-1)/m$, so the boundary term at $1$ vanishes and the remaining integrand is a polynomial given by the finite geometric sum. Its value is $-H_m/m$. The same rational identity holds for the Coleman integral with the usual logarithm and tangential endpoint values.

In fact one can construct the primitive without invoking integration across an unspecified path. For $\mathcal D(z)=\sum_{m\ge1} D_m z^m$, put $A(z)=\sum D_mz^m/m$ and $B(z)=\sum D_mz^m/m^2$. Let $C$ be the analytic primitive, zero at zero, of $(A(z)-A(1))/(1-z)$, which has a removable singularity at $1$. Then
\[
A(z)\log z-B(z)-(A(z)-A(1))\log(1-z)-C(z)
\]
has derivative $\mathcal D(z)\log(z/(1-z))/z$ and endpoint difference $-B(1)-C(1)$. Over $\mathbb C$ use the real segment and the rapid coefficient decay. Over $\mathbb Q_p$ division by the integer denominators costs only subexponential factors, so all the analytic parts converge on $|z|_p<p$. The two vanishing logarithmic boundary terms have the same evaluation using the fixed branch of $\log_p$. Thus the endpoint difference is $\sum_{m\ge1}D_m H_{m-1}/m$ in each case. The central comparison becomes
\[
 L''(E,1)=\frac{2}{h^2}\int_0^1\mathcal D_\infty(z)\log\!\left(\frac{z}{1-z}\right)\frac{dz}{z},
 \qquad 0=\frac{2}{h^2}\int_0^1\mathcal D_p(z)\log_p\!\left(\frac{z}{1-z}\right)\frac{dz}{z}.
\]
The second identity is the exact order-four ordinary result. Over $\mathbb R$, $z=x/(1+x)$ gives the log moment of $R_h(x)=-x\sum_n a_n/[n(n^h+x)]$ against $dx/x$, since $\mathcal D_\infty(z)=(1+x)R_h(x)$. The formula avoids sorting by Tate twist. Transferring the endpoint value still requires a comparison of the resolvents. [Coleman logarithmic integration](https://doi.org/10.1007/BF01399500) · [Lean harmonic coefficient identity](../CongruentLogPeriods.lean)

For completeness the flat complex endpoint is oscillatory. If the $u$ range over the $h$ roots of $u^h=-x$, partial fractions give $R_h(x)=h^{-1}\sum_{u^h=-x}R_1(-u)$. This follows since $x/(n^h+x)$ has simple partial-fraction coefficients $-u/h$ at $n=u$. The formula for $R_1(c)$ in terms of $K_1(2\alpha\sqrt{mc})$, with $\alpha=2\pi/\sqrt{\operatorname{cond}(E)}$, extends to $|\arg c|<\pi$ by normal convergence of the Bessel series on compact subsets of that slit plane. On each of the finitely many rays of $-u$, the term with $m=1$ dominates. The large-argument asymptotic of $K_1$ gives $R_1(c)=\sqrt{\pi\alpha}\,c^{1/4}e^{-2\alpha\sqrt c}(1+O(|c|^{-1/2}))$. With $\theta=\pi-\pi/h$ and $v=x^{1/(2h)}$, the two rays with arguments $\pm\theta$ have the slowest exponential decay, giving
\[
R_h(x)=\frac{2\sqrt{\pi\alpha}}h x^{1/(4h)}e^{-2\alpha v\cos(\theta/2)}
\Big(\cos(2\alpha v\sin(\theta/2)-\theta/4)+O_{E,h}(v^{-1})\Big).
\]
Choosing positive $v$ where the cosine alternates between $1$ and $-1$ gives infinitely many sign changes as $z$ approaches $1$ from below. The coarser progression therefore cannot reduce the zero question to a finite count of sign changes of this resolvent. [The $R_1$ Bessel identity](congruent-mixed-log-periods-57715.md#a-single-parameter-resolvent-of-the-logarithmic-convolution) · [Bessel asymptotic](https://dlmf.nist.gov/10.40.E2)

## A rational Gaussian generating function and its local parity

There is an alternate common rational generating function for the Gaussian coefficient data. Set $d=57715$, $M=4d$, $L=M/2$, and let $W(a,b)$ be the signed residue function in the Gaussian Hecke formula. It is odd in $a$, even in $b$, and each of the translations by $(L,0)$ and $(0,L)$ multiplies it by $-1$. For $|X|,|Y|<1$, set
\[
S(X,Y)=\sum_{a,b\ge0} W(a,b)X^aY^b
=\frac{\sum_{0\le r,s<L}W(r,s)X^rY^s}{(1+X^L)(1+Y^L)},
\quad Q(X,Y)=2S(X,Y)-S(X,0).
\]
The factor two in $Q$ counts the two half-planes in $b$ and the subtraction leaves the horizontal axis counted once. The rational identities
\[
Q(X^{-1},Y)=Q(X,Y),\qquad Q(X,Y^{-1})=-Q(X,Y)
\]
follow by reversing the coefficients in a full period. In the first identity the numerator is odd and has no boundary coefficient. In the second it is even and $S(X,Y^{-1})=-S(X,Y)+S(X,0)$, with the boundary correction canceled in $Q$.

At odd $p$, both denominator factors are units in $\mathbb Z_p[[T,U]]$ for $X=1+T,Y=1+U$. Thus $Q$ is the Amice transform of a bounded distribution $\lambda_p$ on $\mathbb Z_p^2$. It is even under the first coordinate reflection and odd under the second by the two rational identities. In particular, its integral against $a\mathbf1_{a^2+b^2\in\mathbb Z_p^\times}\langle a^2+b^2\rangle^{-s}$ is identically zero. The same holds with any continuous function of the norm in place of the last two factors. So the additive rational cone distribution annihilates the whole norm family, while the ordinary Katz restriction has exact order four. This calculation only concerns the bounded measure obtained from $Q$. [Gaussian residue weights](congruent-57715-log-laplacian.md#fourier-coefficients-of-the-source) · [Elliptic Eisenstein cocycle construction of an ordinary measure](https://arxiv.org/abs/2412.11332)

The complex heat calculation shows exactly where the nonzero values from $Q$ occur. Let $H(t)=\tfrac12\sum_{a,b\in\mathbb Z}aW(a,b)e^{-t(a^2+b^2)}$ for $t>0$. Inverse Gaussian transforms on vertical lines with negative real part express $H(t)$ as the double integral of $e^{(z^2+w^2)/(4t)}\partial_z Q(e^z,e^w)$, with each line normalized by $1/(i\sqrt{4\pi t})$. This follows termwise since the generating series converges absolutely on these lines. Integration by parts replaces $\partial_z Q$ by the factor $-z/(2t)$ multiplying $Q$. The new integrand is odd under each of $z\mapsto-z$ and $w\mapsto-w$. Hence replacing either negative vertical contour by its positive reflection changes the sign, and their difference is the sum of residues, with the sign of a clockwise contour. Horizontal edges at heights $\pm2\pi J$ vanish by the Gaussian factors and the denominators there stay away from zero.

Only the pairs $(z,w)=(2\pi i k_1/M,2\pi i k_2/M)$ with $k_1,k_2$ odd contribute. The simultaneous residue of $Q(e^z,e^w)$ there is $2\widehat W(k)/M^2$, by differentiating the two denominator factors and using the two alternating halves of each full period. Both Fourier sums on the right below are absolutely convergent for $t>0$, and the double residue calculation yields
\[
H(t)=-\frac{i\pi^2}{2M^3t^2}\sum_{k_1,k_2\ \mathrm{odd}}k_1\widehat W(k)e^{-\pi^2|k|^2/(M^2t)}.
\]
This also matches the differentiated Poisson identity. The complex contour shift collects residues at roots with $X^L=Y^L=-1$. None lie in the two ordinary Amice disks around $(1,1)$. The rational generating function therefore identifies explicit complex contributions that are absent from its naive local norm integral. The cancellation of their complex second logarithmic moment remains open. [Independent Poisson formula and continuation](congruent-57715-log-laplacian.md#exact-identity)
