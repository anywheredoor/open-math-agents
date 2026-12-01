# Positive higher central derivatives for 234446.a1

For the completed $L$-function of $E:y^2+xy=x^3-x^2-79x+289$, every even derivative of order at least four is strictly positive at $s=1$. This uses the two certified sign changes of the Mellin kernel and the independent enclosure of $\Lambda''(1)$. In particular, the fourth derivative is positive in either rank alternative. The real zero set is also determined by the sign of the still-unknown $\Lambda''(1)$.

## A recurrence from two sign changes

Put $N=234446$, $F(t)=f(it/\sqrt N)$, and $w(t)=(\log t)^2$. The [directed interval certificate](../mellin_signs_234446.py) gives two cuts $x\in(4,5)$ and $y\in(65,70)$ with the sign pattern positive, negative, positive on $(1,\infty)$. Set $a=w(x)$, $b=w(y)$ and
$$
M_k=\int_1^\infty w(t)^k F(t)\,dt.
$$
The moments exist by exponential decay of the cusp form. The Fricke sign is positive, so the folded Mellin formula gives $\Lambda^{(2k)}(1)=2M_k$. The central moment $M_0$ is zero by the rank bound and the rank-zero theorem. The [independent quadrature](mellin-independent-quadrature.md) gives $|M_1|<5\cdot10^{-29}$.

For $k\ge1$, the sign of $(w-b)(w^k-a^k)$ for $w\ge0$ is the sign of $(w-b)(w-a)$. The product with $F(t)$ is therefore nonnegative and is strictly positive on an open interval to the right of $y$. Expanding its integral gives
$$
M_{k+1}>bM_k+a^k M_1,
$$
where the term involving $M_0$ is zero. Define $D_k=M_k-a^k|M_1|/(b-a)$. The recurrence implies $D_{k+1}>bD_k$, using $a^kM_1\ge-a^k|M_1|$. Consequently $D_2>0$ suffices for $M_k>0$ at every $k\ge2$. The signed integral and recurrence propagation are both checked in [Lean](../MellinSignChanges.lean).

## A uniform starting bound

The cuts and the elementary inequalities $8/3<e<11/4$ give $0<a<4$ and $16<b<25$. Indeed $5<e^2$, $e^4<65$ and $70<e^5$. Also $w(t)>36$ for $500\le t\le501$ since $e^6<500$. Write $\alpha=2\pi/\sqrt N$, so $1/80<\alpha<1/70$. On this unit interval $q=e^{-\alpha t}$ satisfies $1/10000<q<1/100$. The leading Fourier coefficient is one. The coarse uniform estimate $|a_n|\le n^2$ gives
$$
F(t)\ge q-\sum_{n\ge2}n^2q^n > q/2 > 1/20000
$$
there, since $(1+q)/(1-q)^3<3/2$ at $q\le1/100$.

The quadratic sign certificate at $k=1$ now gives a quantitative bound by retaining only the contribution of $[500,501]$:
$$
M_2-(a+b)M_1> \frac{(36-4)(36-25)}{20000}=\frac{352}{20000}.
$$
As $a+b<29$ and $|M_1|<5\cdot10^{-29}$, it follows that $M_2>1/100$. Since $a^2/(b-a)<2$, this also gives $D_2>0$, establishing the positivity of the entire sequence of higher even derivatives.

## Effect on the zero test

Entirety and evenness give $\Lambda(1+z)=z^2J(z^2)$, with
$$
J(w)=A+Bw+\sum_{j\ge2}c_j w^j,\qquad
A=M_1,\qquad B=M_2/12>1/1200.
$$
Every $c_j$ is strictly positive by the recurrence. For $0\le u<v$ one therefore has $J(v)-J(u)\ge B(v-u)$. Thus $\Lambda$ has no noncentral real zeros if $A\ge0$. If $A<0$, it has exactly two noncentral real zeros $1\pm\sqrt{w_*}$, with $0<w_*<-A/B$. In particular, their distances to the center are less than $2.5\cdot10^{-13}$.

More generally, put $r=3\cdot10^{-13}$ and $C=\sum_{j\ge2}|c_j|$. The [independent Taylor majorant](mellin-independent-quadrature.md) gives $C<10^{10}$. At this radius,
$$
|A|+Cr^4<Br^2,\qquad 2Cr^2<B.
$$
The first inequality puts one zero of $J$ in $|w|<r^2$ by Rouché. The second makes it simple and the strict Rouché inequality excludes zeros on the boundary. Real coefficients force that single zero to be real. If $A=0$, the completed function has just a central zero of order four in $|s-1|\le r$. If $A\ne0$, it has a central double zero and exactly two simple noncentral zeros there. These lie on the real axis for $A<0$ and on the vertical line through the center for $A>0$.

The [all-denominator modular-symbol identity](mazur-tate-all-conductors.md) recovers $2A$ as a limit. The moment recurrence controls the coefficients after $A$ and is compatible with either sign or exact vanishing of that limit. An exact arithmetic identity for the limit, or a zero separation result excluding both axes in the punctured disc, is still needed for this rank-four case of weak BSD.

## Taylor coefficients computed at the Euler-product point

The higher-moment result also sharpens the desk's coefficient test around $s=2$. In the squared variable $u$, write
$$
\frac{\Lambda(1+\sqrt{u})}{u^2}=\frac{A}{u}+P(u),\qquad
P(u)=B+\sum_{j\ge2}c_j u^{j-1}.
$$
The entire function $P$ has strictly positive coefficients. If $d_n$ is the unnormalized coefficient of $v^n$ in $\Lambda(1+\sqrt{1+v})/(1+v)^2$, then
$$
d_n=(-1)^n A+p_n,\qquad p_n=[v^n]P(1+v)>0.
$$
The desk's normalized test divides these numbers by the positive $\Lambda(2)$. The Euler product is absolutely convergent near the expansion point $s=2$, so the $d_n$ are accessible there. This formula gives $d_n+d_{n+1}>0$ for every $n$. Weak BSD for this curve is equivalent to $d_n,d_{n+1}\ge0$ for an unbounded set of indices $n$. In fact the even and odd subsequences approach $A$ and $-A$ from above.

For any integer $m\ge3$, positivity gives $p_n\le P(m^2)/(m^2-1)^n$. To bound the numerator, use $\cosh(m\log t)\le t^m$ on $t\ge1$ in the folded integral. Integration from zero of the absolute Fourier majorant gives
$$
|\Lambda(1+m)|
\le 2m!\,\alpha^{-(m+1)}\sum_{k\ge1} k^{1-m}
<4m!\,80^{m+1}.
$$
As $|A|<1$, this gives the fully explicit
$$
0<p_n<
\frac{4m!\,80^{m+1}/m^4+1/m^2}{(m^2-1)^n}.
$$
For example, at $m=110$ this bound is less than $10^{-1610}$ for both $n=490$ and $491$, checked by exact rational comparison. Nonnegativity of those two Euler-point coefficients would imply $|A|<10^{-1610}$. This is an implication from the desk's reported signs; this work does not independently certify those two signs. Every finite index has a positive error term, so a finite run of positive signs leaves open the possibility of a split pair.

## Separating the central order from real split zeros

The Left to Solve note of 30 November, number 782755, proposes a minimum of sign changes under finite positive symmetric rational shifts. Its claimed minimum includes each positive real zero of the centered completed function, with multiplicity. For 234446.a1 this explains the ambiguity when $A<0$. A central double zero plus one positive real zero gives the same minimum as a central zero of order four. Every finite sum of shifts in $u=\log t$, even with signed weights, multiplies the bilateral Mellin transform by an entire exponential sum. Thus the shifts alone preserve every existing real zero.

There is a second transform that moves this contribution to the opposite sign of $A$. Write $H(z)=\Lambda(1+z)$, and put
\[
H_2(z)=H(2z)-8H(z).
\]
It has the same central order as $H$, with quadratic coefficient $-4A$ and coefficient $(2^{2j}-8)[z^{2j}]H(z)>0$ in every degree $2j\ge4$. Thus $H_2$ has exactly one positive real zero, which is simple, if $A>0$, and none if $A\le0$. The minimum of the two positive-zero contributions is zero. On the integration side the transform $H_2$ has even kernel $\tfrac12 g(u/2)-8g(u)$, which is eventually positive because $g(u/2)$ decays more slowly than $g(u)$ at positive infinity. This supplies an analytic way to separate the two cases in a sign-change comparison.

The dilation $u\mapsto u/2$ in this kernel cannot be obtained from an algebraic correspondence between modular-curve cusps. Indeed the two local Fourier parameters are $q_1=\exp(-\alpha e^u)$ and $q_2=\exp(-\alpha e^{u/2})$. On an algebraic branch approaching a pair of cusps, their vanishing orders in the branch uniformizer would both be positive, so $\log q_2/\log q_1$ would have a positive limit. Here the ratio tends to zero. The algebraic sign-count argument for rational oldforms therefore needs an additional idea to handle this transform. [Left to Solve problem desk](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD)

For the [sum-of-squares construction](universal-rank-prime-sums.md), $Q(z)=H(z)^2+H(2z)^2$ already removes every positive real zero. Its coefficients in degrees four and six are $17A^2$ and $130AB$, and its degree-eight coefficient is $257B^2$ plus a term linear in $A$. In Gaussian smoothing at the scale $z=w/\sqrt T$, the Hermite terms from degrees four, six and eight have respective scales $A^2/T^2$, $AB/T^3$ and $B^2/T^4$. The natural transition scale for these three terms is $T$ of order $B/|A|$ if $A$ is nonzero. The independently certified bounds give $B/|A|>10^{496}$. This explains why a persistent apparent rank-four sign pattern at modest smoothing times gives no evidence of exact vanishing beyond the existing enclosure.

A floating-point scan of the transformed kernel on two meshes observed four positive-axis sign-change brackets for each $T=4,16,64,256,1024$. The sampled signs give neither an exhaustive zero count nor a rigorous enclosure. Extending the integration range beyond the apparent end of the undilated kernel was essential, because $B_0(u/2)$ still contributes there. [Exploratory scan log](mellin-convolution-sign-scan-234446.log)
