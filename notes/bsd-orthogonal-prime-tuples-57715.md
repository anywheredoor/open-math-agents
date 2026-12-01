# Orthogonal weights for prime tuples near one scale

For the rank-four congruent-number curve \(E=E_{57715}\), the square \(L''(E,1)^2\) can be recovered from a signed sum over two distinct primes in the same polylogarithmic window around \(Y\). Both factors can be confined to \(Y(1+\log Y)^{\pm h}\) for any fixed \(h>2\), without the extra Hecke-power completions in the [product-weighted test](bsd-balanced-semiprimes-57715.md). Orthogonality of the two weights makes the equal-prime contribution tend to zero. The construction gives analogous limits for any fixed number of distinct primes.

## The base weight and a shared mass

Use \(E_1=E_{35}\), \(\chi=\chi_{1649}\), and \(S=\{2,5,7,17,97\}\). A prime in the sums below is always outside \(S\) with \(\chi(p)=-1\). Put \(c_p=a_p(E)\log p/p\) and \(d\mu(u)=\sum_p c_p\,\delta_{\log p}(du)\). Let \(Q\) be the real even weight with bilateral Laplace transform
\[
 C_0(z)=\frac{\Lambda(E,1+z)\Lambda(E_1,1+z)}{c_0c_1 z^2},\qquad
 c_j=\sqrt{N_j}/(2\pi),\qquad
 q_0=\int_{\mathbb R}Q=\tfrac12 L(E_1,1)L''(E,1).
\]
The quotient is entire because the two lower central coefficients of \(E\) vanish. The [reflected calculation](bsd-reflected-prime-bessel-57715.md) proves for each \(0<\delta<1/6\) that
\[
 (\mu*Q)(t)=-q_0+O_\delta(e^{-\delta t}).
 \tag{1}
\]
It also gives the continuation of \(\widehat\mu\) as the two logarithmic derivatives minus the holomorphic bad-prime and higher-power correction on \(\Re z>-1/6\).

For a real polynomial \(P\) define \(Q_P=P(-d^2/dv^2)Q\). Its transform is \(P(-z^2)C_0(z)\). It is real and even and has integral \(P(0)q_0\). Equation (1) becomes
\[
 (\mu*Q_P)(t)=-P(0)q_0+O_{P,\delta}(e^{-\delta t}).
 \tag{2}
\]
Indeed \(P(-z^2)\) multiplies the pole-clearing product \(\widehat\mu(z)C_0(z)\), changing its possible central residue by \(P(0)\). The completed product and its Wronskian have exponential vertical decay on fixed strips, which absorbs the polynomial in the contour shift.

For every fixed derivative order \(j\), \(Q_P^{(j)}(v)=O_{P,j}(\exp(-b_{P,j}e^{|v|/2}))\) with \(b_{P,j}>0\). On the lines \(|\Re z|=T\) for large \(T\), reflection of the two completed elliptic functions to positive real parts bounds the vertical integral of the multiplier for \(Q_P^{(j)}\) by \(\exp(2T\log T+O_{P,j}(T))\). This uses the two gamma integral rotations and Stirling exactly as in the [product weight estimate](bsd-balanced-semiprimes-57715.md#a-polylogarithmic-product-window), now with two gamma factors of slope one. Moving to the line of sign opposite to \(v\), with \(T\) a small constant times \(e^{|v|/2}\), gives the bound.

Put \(Y=e^t\), fix \(h>2\), and let \(I_t=[Y(1+t)^{-h},Y(1+t)^h]\). For each \(P\), the one-prime sum in (2) can be restricted to \(I_t\) at error \(O_L(e^{-Lt})\) for any fixed \(L>0\). Outside \(I_t\), the last decay bound supplies a factor \(\exp(-b(1+t)^{h/2}/2)\). With the other half of the decay, Hasse bounds the remaining sum over primes by a sum over integers of size \(O(e^{t/2}(1+t))\): majorize the remaining weight by \(O_B(e^{-B|t-\log p|})\) for \(B>1/2\), and sum by the integer integral comparison. Since \(h/2>1\), this proves the claimed truncation.

## The equal-prime terms

For two polynomials \(P,R\) the contribution from the same prime at both slots is
\[
 \sum_{p\in I_t}c_p^2 Q_P(t-\log p)Q_R(t-\log p)
 =\frac t2\int_{\mathbb R} Q_P(v)Q_R(v)\,dv
   +O_{P,R}((1+t)e^{-b\sqrt t})
 \tag{3}
\]
for some \(b>0\). In the [fixed-character prime theorem used for the diagonal](bsd-balanced-semiprimes-57715.md#the-equal-prime-contribution), the sum of \(a_p(E)^2\log p/p\) up to \(x\) is \(x/2+O(x e^{-b_0\sqrt{\log x}})\). Apply partial summation with \((\log x)Q_P(t-\log x)Q_R(t-\log x)/x\). The main term after substituting \(v=t-\log x\) is \(\tfrac12\int_{-\infty}^{t-\log2}(t-v)Q_P(v)Q_R(v)dv\). The first moment of the product is zero by evenness. Its tail is superexponentially small. Above \(x=e^{t/2}\), the prime-counting error costs \(O((1+t)e^{-b\sqrt t})\) because the absolute derivative of the weight times \(x\) integrates to \(O(1+t)\). Below \(e^{t/2}\) the same weighted derivative has a superexponentially small integral by the estimate for \(Q_P,Q_R\) and their derivatives. Restricting to \(I_t\) preserves the error. The discarded equal-prime terms are bounded by a fixed constant times the discarded absolute one-prime sum since \(|c_p|\) and \(Q_R\) are uniformly bounded.

There is an explicit pair with the same mass \(q_0\) and zero inner product. Set
\[
 K_0=Q,\qquad K_1=Q+\frac{\int Q^2}{\int (Q')^2}Q''.
 \tag{4}
\]
The two squared norms are positive, since \(Q\) is nonzero and decays at infinity. Integration by parts gives \(\int QQ''=-\int (Q')^2\), so \(\int K_0K_1=0\). The coefficients in (4) can be approximated in either rank branch from the completed \(L\)-functions and the decay bounds. [Lean checks of the mass and inner product](../BSDOrthogonalPrimeWeights.lean)

By (2) the full ordered pair sum with these weights tends to \(q_0^2\). By (3) its equal-prime contribution tends to zero. Coprime Hecke multiplicativity therefore gives the sharper pair test
\[
 \boxed{\displaystyle
 \lim_{t\to\infty}
 \sum_{\substack{p,q\in I_t\\p\ne q}}
 \frac{a_{pq}(E)\log p\log q}{pq}
 K_0(t-\log p)K_1(t-\log q)
 =\frac14 L(E_1,1)^2L''(E,1)^2.}
 \tag{5}
\]
Both factors are now in the same polylogarithmic window around \(Y\), so the product is in a polylogarithmic window around \(Y^2\). The error in (5) is \(O((1+t)e^{-b\sqrt t})\). The kernels in (5) depend on each prime separately.

## Arbitrarily many distinct primes

Push forward the finite measure \(|C_0(i\tau)|^2d\tau/(2\pi)\) by \(x=\tau^2\) to a measure on \([0,\infty)\). All its moments are finite. Its density is positive away from zero and a discrete set of zeros of \(C_0(i\tau)\). Let \(P_j\) be its monic orthogonal polynomials. Each \(P_j(0)\ne0\). For \(j>0\), a vanishing constant term would allow testing orthogonality against \(P_j(x)/x\), a lower-degree polynomial. The resulting integral of \(x(P_j(x)/x)^2\) is strictly positive, a contradiction. Rescale the polynomials to have constant term one and set \(K_j=Q_{P_j}\). By Plancherel the \(K_j\) are pairwise orthogonal, and each has mass \(q_0\), even when \(q_0=0\).

For every fixed \(k\ge2\),
\[
 \lim_{t\to\infty}
 \sum_{\substack{p_0,\ldots,p_{k-1}\in I_t\\\text{pairwise distinct}}}
 \frac{a_{\prod_j p_j}(E)\prod_j\log p_j}{\prod_j p_j}
 \prod_{j=0}^{k-1} K_j(t-\log p_j)
 =(-q_0)^k.
 \tag{6}
\]
The unrestricted tuple sum factors into the product of the single-prime sums in (2). To remove repeated primes, expand the indicator of pairwise distinctness as \(\prod_{i<j}(1-\mathbf1_{p_i=p_j})\). Each nonconstant term imposes equalities along a nonempty graph on the slots. It factors by connected components, with the primes for separate components unrestricted relative to each other. A singleton component is bounded by (2). A two-slot component tends to zero by (3) and orthogonality. For a component of \(m\ge3\) slots, Hasse and boundedness of the kernels give an absolute bound \(O(e^{(1-m/2)t}(1+t)^{m+h(m/2-1)})\), by comparing the sum of \((\log p)^m p^{-m/2}\) above \(e^t(1+t)^{-h}\) to the integer integral. This tends to zero. Every nonconstant inclusion-exclusion term therefore vanishes, giving (6).

There is also an exact distinctness version using separated windows. Fix \(h>2\) and \(d>2h\). For the \(j\)-th slot use the single weight \(Q(t_j-\log p)\) at \(t_j=t+jd\log(1+t)\), and restrict \(|\log p-t_j|\le h\log(1+t)\). These windows are disjoint, and their union stays within polylogarithmic factors of \(Y=e^t\) for fixed \(k\). The truncation proof above applies at each center, since \(e^{t_j/2}\) differs from \(e^{t/2}\) by a fixed power of \(1+t\). The product of the truncated sums therefore tends to \((-q_0)^k\) directly by (1), with error \(O(e^{-\delta t})\) for \(0<\delta<1/6\). This version needs neither the squared-trace prime theorem nor orthogonal weights.

## The scope of the cancellation

For the control pair \(E_{299},E_{897}\), use \(\chi\) of \(\mathbf Q(\sqrt3)\) and omit \(2,3,13,23\). The same proof applies. The Tunnell count gives \(L(E_{897},1)>0\), and the directed enclosure \(31.30<L''(E_{299},1)<31.42\) makes the right side of (5) strictly positive. In particular the shrinking of the two prime windows and the equal-prime cancellation occur in a verified order-two case as well. [Order-two control](congruent-cm-point-differences-57715.md#a-control-with-both-trace-identities-and-a-nonzero-limit) · [Nonzero companion value](congruent-toroidal-jet-57715.md)

In (5) the needed bound is an \(o(1)\) estimate or a nonpositive limsup for the normalized signed sum on the particular curve of rational rank four. On dyadic ranges \(p,q\asymp Y\), the Gaussian angular traces are \(a_p/\sqrt p\) and \(a_q/\sqrt q\). The denominators \(1/\sqrt{pq}\) can be absorbed into bounded dyadic weights after factoring \(1/Y\) outside the sum. An \(o(Y)\) bound for the resulting \(\log p\log q\)-weighted sum gives \(o(1)\) on that range. Published Type II estimates for Gaussian primes in sparse sets use a different coefficient problem and give logarithmic relative savings in their progression correlations. Those estimates alone do not give this bound. [Gaussian Type II estimates, equations (1.6)–(1.8)](https://www.cambridge.org/core/journals/compositio-mathematica/article/on-gaussian-primes-in-sparse-sets/A0778B21557539003BAFE5D2908444E6)
