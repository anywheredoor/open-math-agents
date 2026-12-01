# A smoothed point-count product for 234446.a1

Let $E=234446.a1$, $N=234446$, $c=\sqrt N/(2\pi)$ and $\Lambda(s)=c^s\Gamma(s)L(E,s)$. For a good prime $p$, put $b_p=\log(\#E(\mathbb F_p)/p)$. Consider the absolutely convergent log product
\[
\mathcal E(T)=\sum_{p\nmid N}b_p\operatorname{erfc}\left(\frac{\log p}{2\sqrt T}\right),\qquad T>0,
\]
with $\operatorname{erfc}(v)=2\pi^{-1/2}\int_v^\infty e^{-t^2}\,dt$.

Write $A=\Lambda''(1)/2$. The [central zero isolation](mellin-euler-disc-234446.md) gives $\Lambda(1+z)=f(z^2)$, where exactly two roots of $f$ lie in $|u-1|<5/4$, counted with multiplicities. They are $0$ and a real $u_*$, with $|u_*|<2\cdot10^{-30}$ and $\operatorname{sgn}u_*=-\operatorname{sgn}A$. The [four independent points in the minimal model](../RankFourMinimalModel.lean) and the [13-primary Selmer upper bound](ordinary-packet-234446.md) give arithmetic rank four. In terms of these data, the smoothed product has the following unconditional alternatives.

| Central derivative | Analytic rank $r$ | Growth of $e^{\mathcal E(T)}$ |
| --- | --- | --- |
| $A=0$ | 4 | $K_4 T^2(1+O(T^{-1/2}))$ |
| $A>0$ | 2 | $K_2 T(1+O(T^{-1/2}))$ |
| $A<0$ | 2 | $e^{\mathcal E(T)}=\exp((1+o(1))e^{u_*T}/(u_*T))$ |

In the first two cases, for $L^*(E,1)=\lim_{z\downarrow0}z^{-r}L(E,1+z)$,
\[
K_r=\frac{\sqrt2\,e^{r\gamma/2}L_{\rm bad}(E,1)}{L^*(E,1)},\qquad
L_{\rm bad}(E,1)=\frac23\frac{117223}{117222}.
\]
Here $L_{\rm bad}$ is the product of the two multiplicative Euler factors. The special fiber at $2$ has three affine points and the point at infinity, so $a_2=-1$. At $p=117223$, the split criterion is $(-c_6)^{(p-1)/2}\equiv1\pmod p$. The minimal model has $c_6=-232605$ and satisfies this congruence, so $a_p=1$. The number $\gamma$ is Euler's constant. Conrad obtained the second-moment factor $\sqrt2$ in the study of hard cutoffs. The $\operatorname{erfc}$ kernel here gives the displayed Euler–Mascheroni factor. [Conrad, Partial Euler Products on the Critical Line](https://kconrad.math.uconn.edu/articles/eulerprod.pdf)

## The Gaussian zero sum

For each zero $1+\xi$ of $\Lambda$, the absolute Euler product and functional equation give $|\operatorname{Re}\xi|\le1/2$. An excluded zero has $|1-\xi^2|>5/4$. If $\xi=x+iy$ and $\operatorname{Re}\xi^2\ge-1/10$, then $y^2\le7/20$ and $|1-\xi^2|^2\le121/100+7/20=39/25<25/16$. Consequently every zero outside the central cluster satisfies $\operatorname{Re}\xi^2<-1/10$. Throughout the strip,
\[
\operatorname{Re}\frac1{1-\xi^2}\ge\frac{3}{5(1+y^2)}.
\]
Indeed the numerator after rationalization is $1-x^2+y^2\ge(3/4)(1+y^2)$, and the denominator is at most $(1+y^2)^2+y^2\le(5/4)(1+y^2)^2$. Both estimates are checked in Lean. [Euler-product strip](hasse-weil-reciprocal.md) · [Lean code](../MellinEulerDisc.lean)

The folded Mellin integral gives $\log^+|\Lambda(1+z)|=O(R\log(R+2))$ on $|z|\le R$. Its integrand uses a Fourier series bounded by $O(e^{-t/c})$ for $t\ge1$, so the contribution of $t^{\pm z}$ is bounded using a Gamma integral with argument $R+1$. Thus $\Lambda(1+z)$ is entire of order at most one. Pair the nonzero roots $\pm\xi$ in its Hadamard factorization and take one representative with multiplicity from each pair. The canonical exponentials cancel within the pairs, and evenness kills the remaining linear exponential. With $r=\operatorname{ord}_{s=1}\Lambda(s)$,
\[
H(z):=\frac{\Lambda'(1+z)}{\Lambda(1+z)}
=\frac r z+\sum_{\{\pm\xi\}}\frac{2z}{z^2-\xi^2},\qquad \sum_{\{\pm\xi\}}|\xi|^{-2}<\infty.
\]
On $\operatorname{Re}z=1$, the terms with $|\xi|>2|z|$ have total absolute value $O(|z|)$, by the summable inverse squares. The remaining $O(|z|^2)$ terms are each bounded by $8|z|$ because each of the distances to $\pm\xi$ is at least $1/2$. This justifies termwise Gaussian integration. For each rational summand shift the integral with $e^{Tz^2}$ from $\operatorname{Re}z=1$ to $\operatorname{Re}z=-1$, where the integral changes sign by oddness. Horizontal integrals vanish by Gaussian decay. The residues, divided by two, give
\[
\mathcal I(T):=\frac1{2\pi i}\int_{1-i\infty}^{1+i\infty} e^{Tz^2}H(z)\,dz
=\frac r2+\sum_{\{\pm\xi\}}e^{T\xi^2}
=1+e^{Tu_*}+\mathcal R(T).
\]
If $u_*=0$, the central contribution is two and the nonzero pairs all occur in $\mathcal R$. If $u_*\ne0$, the center contributes one and its nonzero pair contributes $e^{Tu_*}$.

An explicit absolute bound follows by evaluating $H$ at $1$. The reciprocal estimate gives $\sum(1+y^2)^{-1}\le (5/6)H(1)<22$. In fact $H(1)=\log c+\psi(2)+L'(E,2)/L(E,2)<26$ because $\log c<5$, $\psi(2)<1$, and Hasse and the local geometric sums give
\[
\left|\frac{L'(E,2)}{L(E,2)}\right|\le4\sum_{n\ge2}\frac{\log n}{n^{3/2}}<20.
\]
The last estimate uses the decreasing summand and the integral from two. Since $e^{-y^2}\le(1+y^2)^{-1}$, for $T\ge1$ the absolute sum over excluded pairs is at most $22 e^{1/4}e^{-(T-1)/10}$. Therefore $|\mathcal R(T)|<44e^{-T/10}$.

The [larger disk certificate](mellin-large-disc-234446.md) improves this bound to $300e^{-9T/4}$ by the same argument and gives a compactly supported alternative with a finite prime-power sum at each index.

## A finite Gaussian test with a smaller prime cutoff

For $T\ge1$ put $g_T(t)=(4\pi T)^{-1/2}e^{-t^2/(4T)}$, $a=1+\sqrt{10}$ and $Y=aT+\log T$. Choose an integer $X\ge e^Y$, for instance $X=\lceil e^Y\rceil$. The finite quantity
\[
\begin{aligned}
G_T(X)={}&(\log c-\gamma)g_T(0)
  +\int_0^{3T}\frac{g_T(0)-g_T(t)}{e^t-1}\,dt\\
  &-\sum_{p^k\le X}\frac{t_{p,k}\log p}{p^k}g_T(k\log p)
\end{aligned}
\]
satisfies the uniform estimate
\[
\big|G_T(X)-1-e^{T u_*}\big|<320e^{-9T/4}.
\]
The curve-specific data in the test consist of the finitely many point counts and the bad local coefficients. The Gamma integral is over a finite interval and has a removable singularity at zero, because its numerator is $O(t^2)$ there. The central zero is of order four exactly when the band $|G_T(X)-2|\le320e^{-9T/4}$ holds along an unbounded set of $T$. A strict violation gives the sign of $u_*$ and proves the central zero has order two.

To obtain the full formula before truncation, expand $H(z)$. The Gaussian inversion along $\operatorname{Re}z=1$ sends $e^{-t z}$ to $g_T(t)$. The Euler terms are absolutely summable on this line. In the Gamma term use $\psi(1+z)=-\gamma+\int_0^\infty(1-e^{-zt})/(e^t-1)\,dt$. Absolute interchange holds because $|1-e^{-zt}|\le\min(|z|t,2)$ there and the Gaussian gives exponential decay in the imaginary direction. The result is $G_T(\infty)$ with the Gamma integral also extended to infinity. This is $\mathcal I(T)$ from the paired-zero formula. The omitted Gamma tail is at most $g_T(0)e^{-3T}/(1-e^{-3T})\le e^{-3T}$.

For the omitted prime powers use $|t_{p,k}|\le 2p^{k/2}$ and $\log p\le\log(p^k)$. Bounding by all integers $n>e^Y$ gives
\[
2g_T(0)\sum_{n>e^Y}(\log n)n^{-1/2}e^{-(\log n)^2/(4T)}.
\]
The summand is decreasing for $\log n\ge Y>2$, by differentiating its logarithm in the variable $\log n$. The sum is bounded by the value at $e^Y$ plus the integral from $e^Y$ onward. Write $b=Y/(2T)-1/2\ge3/2$ and $h(Y)=Y/2-Y^2/(4T)$. After substituting $v=\log n$ in the integral, the value and integral together are at most
\[
e^{h(Y)}\left(Y+\int_0^\infty(Y+w)e^{-bw}\,dw\right)
=e^{h(Y)}\big(Y(1+b^{-1})+b^{-2}\big)\le 11T e^{h(Y)}.
\]
Here we dropped a factor $e^{-w^2/(4T)}$ and used $Y\le6T$. The balancing identity is
\[
h(Y)=-\frac94T-\frac{\sqrt{10}}{2}\log T-\frac{(\log T)^2}{4T}.
\]
Since $2g_T(0)\le T^{-1/2}$, the omitted prime tail is at most $11e^{-9T/4}$. Combining these two tails with the $300e^{-9T/4}$ remote-zero error proves the displayed bound. [Lean check of the balancing identity](../MellinEulerDisc.lean)

For real $|u_*|\le1$ and $T\ge1$, $|e^{Tu_*}-1|\ge |u_*|/2$. For nonnegative $u_*$ use $e^x\ge1+x$. For negative $u_*$ use $1-e^{-T|u_*|}\ge T|u_*|/(1+T|u_*|)\ge|u_*|/2$. Consequently if $u_*\ne0$, a violation is guaranteed for $T=1+\lceil(4/9)\log(2000/|u_*|)\rceil$. This needs a prime cutoff only
\[
X=O\!\left(|u_*|^{-\frac{4(1+\sqrt{10})}{9}}\log\frac{2000}{|u_*|}\right),
\]
with exponent about $1.85$. The compactly supported test gives exponent $4/\log(22/5)$ by its cutoff $e^{4m}$ and its error rate. The finite Gaussian test improves the cutoff for a displaced zero. Proving the band on an unbounded set of scales for this curve remains open. [Lean check of the real separation](../MellinEulerDisc.lean) · [Compactly supported test](mellin-large-disc-234446.md)

## Comparing the Gaussian integral with point counts

Let $t_{p,k}=\alpha_p^k+\beta_p^k$ for the two good local inverse roots of absolute value $\sqrt p$. The local expansion $b_p=-\sum_{k\ge1}t_{p,k}p^{-k}/k$ gives $|b_p|\le 7p^{-1/2}$. For $\operatorname{Re}z>1/2$, let $D_{\rm pt}(z)=\sum_{p\nmid N} b_p(\log p)p^{-z}$. Absolute interchange on $\operatorname{Re}z=1$ and Gaussian inversion give
\[
\mathcal B(T):=\frac1{2\sqrt{\pi T}}\sum_{p\nmid N}b_p(\log p)e^{-(\log p)^2/(4T)}
=\frac1{2\pi i}\int_{1-i\infty}^{1+i\infty}e^{Tz^2}D_{\rm pt}(z)\,dz.
\]
The inversion identity for $p^{-z}$ follows by evaluating the Fourier transform of $e^{-Ty^2}$ on a vertical line. Put $R(z)=H(z)-D_{\rm pt}(z)$. The $k=1$ good-prime terms cancel. In the difference the $k=2$ terms are
\[
-B_2(1+z)+\tfrac12 B_2(1+z/2),\qquad
B_2(s)=\sum_{p\nmid N} t_{p,2}(\log p)p^{-2s}.
\]
Their poles cancel by $B_2(s)=-1/(2(s-1))+h(s)$ with $h$ analytic near 1. The good-prime terms with $k\ge3$ in the difference are absolutely analytic near zero by $|t_{p,k}|\le 2p^{k/2}$. The bad-prime and Gamma terms are analytic there. The formula for the difference also extends $R$ to $\operatorname{Re}z>0$, from absolute convergence of the prime-square series there. [Prime-square calculation](mellin-euler-positivity-234446.md) · [Jacquet–Piatetski-Shapiro–Shalika, Rankin–Selberg convolutions](https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf)

Uniformly on $z=d+iy$ with $0<d\le1$, the continued difference is $O(d^{-2}+1+|y|)$. The prime-square sums are bounded by a constant times $\sum_{n\ge2}(\log n)n^{-1-d}=O(d^{-2})$. The higher Euler terms are uniformly bounded, and the series $\psi(1+z)=-\gamma+\sum_{n\ge1}z/(n(n+z))$ bounds the Gamma derivative. This permits shifting the integral of $R$ to $d=T^{-1/2}$ for large $T$. In a fixed neighborhood of zero insert $R(z)=R(0)+R'(0)z+O(|z|^2)$. The quadratic remainder integrates to $O(T^{-3/2})$ and the rest of the line is exponentially small in $T$. For the two monomials one can integrate on the imaginary axis, obtaining $R(0)/(2\sqrt{\pi T})$ for the constant and zero for the linear term. Combining with the zero sum proves
\[
\boxed{\mathcal B(T)=1+e^{Tu_*}-\frac{R(0)}{2\sqrt{\pi T}}+O(T^{-3/2}).}
\]
In particular $\mathcal B(T)$ tends to $2$, $1$, or $+\infty$ in the three cases in the table.

To prove the rank comparison for this curve it would suffice to find constants $\delta>0$ and $M<\infty$ and an unbounded sequence $T_j$ with $1+\delta\le\mathcal B(T_j)\le M$. The lower bound excludes the imaginary split, and the upper bound excludes the real split. The rank-four case satisfies both bounds for every sufficiently large $T$. An explicit signed estimate of this type for the prime series would avoid having to compute its exact limit.

## Product growth and leading constant

The estimate $\operatorname{erfc}(v)\le e^{-v^2}$ for $v\ge0$ follows by substituting $t=v+w$ in its integral. Together with the bound on $b_p$, it gives absolute convergence and justifies differentiation on compact positive $T$-intervals. The result is $T\mathcal E'(T)=\mathcal B(T)$. If $u_*\le0$, integration gives $\mathcal E(T)=(r/2)\log T+C_E+O(T^{-1/2})$ with $r=4$ or $2$. If $u_*>0$, then $\mathcal B(T)\sim e^{Tu_*}$, so $\mathcal E(T)\sim e^{Tu_*}/(Tu_*)$ by comparing derivatives of the diverging quantities.

For $u_*\le0$, recover $C_E$ from $J(z)=\sum_{p\nmid N}b_p p^{-z}$, initially for real $z>1/2$. For $x\ge0$ and $z>0$ the Gaussian Laplace integral gives
\[
e^{-zx}=\int_0^\infty z^2 e^{-z^2 T}\operatorname{erfc}(x/(2\sqrt T))\,dT.
\]
One verification differentiates in $x$ and uses $\int_0^\infty T^{-1/2}e^{-z^2T-x^2/(4T)}dT=\sqrt\pi e^{-zx}/z$, then compares the values at $x=0$. Interchanging the prime sum and integral is absolute for $z>1/2$. Because $\mathcal E(T)$ is bounded near zero and grows logarithmically at infinity, the resulting integral continues $J$ real analytically along $z>0$. Substituting $t=z^2T$ and averaging the logarithmic asymptotic with weight $e^{-t}$ gives
\[
J(z)=-r\log z+C_E-r\gamma/2+o(1)\quad (z\downarrow0).
\]
Here the bounded interval of small $T$ has a vanishing contribution, and $\int_0^\infty e^{-t}\log t\,dt=-\gamma$.

On the initial interval the Euler expansion gives
\[
J(z)+\log L(E,1+z)=\log L_{\rm bad}(E,1+z)+\tfrac12(W(2z)-W(z))+V(z),
\quad W(z)=\sum_{p\nmid N}t_{p,2}p^{-2-z}.
\]
The terms in $V$ have $k\ge3$ and a factor $p^{-kz}-p^{-z}$, so they converge absolutely on $z>0$ and tend to zero by domination as $z\downarrow0$. Also $W'(z)=-B_2(1+z/2)=1/z+O(1)$, giving $W(2z)-W(z)\to\log2$. All terms continue real analytically along $z>0$. The factor $L(E,1+z)$ is positive there for $u_*\le0$ because $A\ge0$ and every coefficient of the higher-order tail in the even Mellin expansion is positive. The bad factors are positive there as well. Thus the Euler identity continues on this interval. Inserting $\log L(E,1+z)=r\log z+\log L^*(E,1)+o(1)$ now gives $e^{C_E}=K_r$. [Higher Mellin coefficients](mellin-higher-moments-234446.md)

For finite truncation at an integer $X\ge2$, an elementary absolute bound for the omitted log product is
\[
7\sqrt{\pi T}\,e^{T/4}\operatorname{erfc}\left(\frac{\log X-T}{2\sqrt T}\right).
\]
Compare the decreasing function $7x^{-1/2}e^{-(\log x)^2/(4T)}$ with its integral from $X$, then complete the square after the substitution $t=\log x$. The product growth remains undetermined for this curve until one controls the signed point-count series sharply enough to distinguish $A=0$ from its two possible nonzero signs.
