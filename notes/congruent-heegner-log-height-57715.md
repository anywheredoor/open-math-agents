# Logarithmic height tests for weak BSD on the rank-four congruent curve

Let \(q=13^m\), and use the height-weighted probability measure \(\nu_q\) on primitive characters of the anticyclotomic \(13\)-power layer used for \(E_{57715}\). The growing split-prime height ratio \(W_q\) from the preceding calculation has an additive test using the singular logarithms of the Artin phases. For \(X=(\log\log q)/10\), the exact asymptotic is
\[
\sum_{\ell\in\mathcal S_X}\mathbb E_{\nu_q}\log|1-\psi(\mathfrak l)|
=\log W_q+\frac14\log\log X+C+o(1),
\]
where \(C\) is independent of \(q\). Here \(\mathcal S_X\) consists of the odd split primes of \(F=\mathbb Q(\sqrt{-2135455})\) up to \(X\) outside \(2\cdot13\cdot2135455\), and \(\mathfrak l\) is a chosen prime above \(\ell\). The logarithm weights the Hermitian height components of the same primitive global Heegner point as \(W_q\). It is a different statistic from the unweighted logarithmic determinant over the primitive components, which tends to zero after division by their number. [The height ratio and primitive projection](congruent-heegner-pro13-height-moments-57715.md#a-growing-split-prime-product-as-the-height-of-one-point)

## Fourier control at all ring-class labels

Put \(p=13\), \(M=7872\) and \(n=p^{m-1}\). Identify the cyclic \(p\)-part of the ring class group at \(q\) with a group of order \(n\), with the prime-to-\(p\) part of order \(M\) factored out. The uniform estimate for the rows \(y\ne0\) applies to every reduced primitive binary form of discriminant \(Dq^2\) or \(D(q/p)^2\), whatever the pro-\(p\) label. After division by \(H_q^{\mathrm{wild}}((1))\asymp\log q\), it gives an error \(O((\log q)^{-6/5})\) for each Fourier coefficient. Keep the remaining exact diagonal terms as coefficients \(b_q(g)\), where \(g\) ranges over the cyclic layer, so
\[
\mathbb E_{\nu_q}\overline{\psi(g)}=b_q(g)+O((\log q)^{-6/5}).
\]
In addition,
\[
\sum_g |b_q(g)|^3\ll 1
\]
with constant independent of \(q\). To see this, a reduced form with leading coefficient \(A\) prime to \(2p\) has a diagonal bounded in absolute value by \(O(A^{-5/12}\log q)\). Move the Mellin line to \(\Re s=3/8\), as in the height Fourier estimate. At the center, the local ratios and their first derivative are \(O_\epsilon(A^{-1/2+\epsilon}(1+\log A))\), using the multiplicative formula, the bound \(|\lambda_{\ell^j}|\le j+1\) and the product rule. The derivative with respect to the normalization factor \(A^{-s}\) contributes \(\log A\), and differentiating the other local factors costs at most \(O_\epsilon(A^\epsilon\log A)\) times the same undifferentiated majorant. Thus one can use any fixed \(\epsilon<1/12\) before absorbing that logarithm. The shifted line contributes \(O_\epsilon(q^{-1/4}A^{-3/8+\epsilon})\), which is also within the bound since \(A\ll q\). A leading coefficient divisible by \(p\) gives no line, and one divisible by 2 gives zero because \(f\) has zero even coefficients.

The leading coefficients at most \(Y\) correspond to ideals of norm at most \(Y\) coprime to the conductor, by extending from the order to the maximal order. There are \(O_F(Y)\) such ideals, by counting lattice points for the finitely many fixed maximal ideal classes. Each ideal represents just one ring class at each conductor. Thus the sum of \(A^{-5/4}\) over those leading coefficients is uniformly bounded. Each label combines at most \(M\) classes at either conductor, with multiplicity at most \(p\) when pulling labels up from \(q/p\). Hölder's inequality then proves the cube-sum bound. [Uniform estimate and the local diagonal formula](congruent-heegner-pro13-height-moments-57715.md#uniform-estimate-for-the-other-rows)

For a split prime \(\ell\in\mathcal S_X\), write \(n_\ell\) for the order of the pro-\(p\) class of \(\mathfrak l\) in the layer of order \(n\). If the image of \(\mathfrak l\) modulo level \(p^j\) is trivial in the pro-\(p\) part, then \([\mathfrak l]^M=1\) in the full ring class group at \(p^j\). Hence \(\mathfrak l^M=(\alpha)\) with \(\alpha\) congruent to a rational unit at \(p^j\). A rational \(\alpha\) is impossible because \(\ell\) splits and \(\mathfrak l^M\) has unequal valuations at the two primes over \(\ell\). Thus the coefficient of \((1+\sqrt D)/2\) in \(\alpha\) is nonzero and divisible by \(p^j\). Its imaginary part and norm give \(p^j\sqrt{|D|}/2\le \ell^{M/2}\). It follows that \(n_\ell\gg q/\ell^{M/2}\) throughout the given prime range for large \(q\). In particular every primitive character takes a nontrivial primitive \(n_\ell\)-th root of unity on \(\mathfrak l\), and the labels \(\mathfrak l^j\), \(0\le j<n_\ell\), are distinct in the cyclic layer.

## Removing the truncation at the logarithmic singularity

For any positive integer \(N\ge2\), define \(h(z)=\log|1-z|\) on \(N\)-th roots other than 1, and set \(h(1)=0\) for the discrete transform. Its constant Fourier coefficient is \(\log N/N\). For \(1\le j<N\), the exact discrete Fourier coefficient is
\[
c_{N,j}=\frac1N\left(\log N-\frac12 D_0(j/N)-\frac12 D_0(1-j/N)\right),
\qquad D_0(t)=\sum_{k\ge0}\left(\frac1{k+t}-\frac1{k+1}\right).
\]
For the proof apply the finite Fourier transform to \(\log|1-rz|=-\sum_{k\ge1}r^k\Re z^k/k\) for \(0<r<1\), then subtract the contribution \(\log(1-r)/N\) of the sample at 1. Group the positive frequencies into the two residue classes \(\pm j\) modulo \(N\). With \(v=r^N\), the difference between \(\sum_{k\ge0}v^{k+t}/(k+t)\) and \(\sum_{k\ge0}v^{k+1}/(k+1)\) tends to \(D_0(t)\), by absolute domination of the difference of denominators and \((v^t-v)\log(1-v)\to0\). The subtraction leaves \(\log((1-r^N)/(1-r))/N\to\log N/N\). The same constant coefficient follows from the product of all \(|1-z|\) at nonidentity roots. Since \(D_0(t)=1/t+O(1)\) uniformly on \(0<t\le1\), for \(1\le j\le N/2\) one has
\[
c_{N,j}=-\frac1{2j}+O\left(\frac{\log N}{N}\right),\qquad c_{N,N-j}=c_{N,j}.
\]
In particular the full coefficient \(\ell^1\) norm is \(O(\log N)\).

Take \(N=n_\ell\), so the sample assigned at 1 contributes no mass. In the exact discrete formula for \(\mathbb E_{\nu_q}h(\psi(\mathfrak l))\), the uniform error on all Fourier labels costs \(O((\log q)^{-6/5}\log N)=O((\log q)^{-1/5})\). For the diagonal terms and \(J=\lfloor\log q/(M\log\ell)\rfloor\), Hölder gives a tail bound \(O(J^{-1/3})\) for the harmonic weights at \(j>J\), using the uniform cube-sum bound and \((\sum_{j>J}j^{-3/2})^{2/3}\ll J^{-1/3}\). The \(O(\log N/N)\) part of each transform coefficient costs \(O((\log N)N^{-1/3})\) by the same inequality. For \(j\le J\) use the earlier small-ideal formula with \(\mathfrak l^j\). Its first correction costs \(O(1/\log q)\) after multiplication by \(1/j\), since \(R'_\mathfrak l^j(1/2)\ll(j+1)^2\ell^{-j/2}\log\ell\) and the weighted sum of those bounds is uniformly bounded for \(\ell\ge3\). The limiting Fourier coefficients \(\mu_{\ell,j}=R_{\mathfrak l^j}(1/2)\) themselves satisfy \(|\mu_{\ell,j}|\ll(j+1)\ell^{-j/2}\). Because \(J\gg\log q/\log X\) and \(N\gg q/X^{M/2}\), all of these errors fit into the uniform conclusion
\[
\mathbb E_{\nu_q}\log|1-\psi(\mathfrak l)|
=-\sum_{j\ge1}\frac{\mu_{\ell,j}}j+O((\log q)^{-1/5})
\qquad(\ell\in\mathcal S_X).
\]
This controls the actual singular logarithm, including character phases within \(1/\log q\) of 1, using more than the weak convergence of the fixed-prime measures.

## Local factors and the rank threshold

Write \(a=a_\ell(E_{57715})\) and \(r_\ell=a/(\ell+1)\). The local ratio gives \(\mu_{\ell,0}=1\), \(\mu_{\ell,1}=r_\ell\), and the recurrence \(\mu_{\ell,j+2}=(a/\ell)\mu_{\ell,j+1}-\mu_{\ell,j}/\ell\). In particular \(\mu_{\ell,2}-r_\ell^2=-1/\ell+a^2/(\ell(\ell+1)^2)\). Hasse's bound and the decay for higher modes give
\[
-\sum_{j\ge1}\frac{\mu_{\ell,j}}j=\log(1-r_\ell)+\frac1{2\ell}+O(\ell^{-3/2}).
\]
The error series is absolutely summable. Summing over the split primes and using their harmonic mass \(\tfrac12\log\log X+C_F+o(1)\) proves the claimed logarithmic identity, since \(X(\log q)^{-1/5}\to0\). [Mertens' theorem in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

For example, at \(\ell=89\) the two recurrence roots are \(A=(-5+8i)/89\), \(\overline A\). The coefficient of \(A^j\) in the expression for \(\mu_{89,j}\) is \(c=1/2+11i/36\) and the other coefficient is its complex conjugate. Thus the limiting real logarithm has the explicit value
\[
2\Re\big(c\log(1-A)\big)=\frac12\log(100/89)+\frac{11}{18}\arctan(4/47).
\]
The logarithm branch is its power series in \(A\), which converges absolutely. [Lean checks of the local normalization](../HeegnerHeightMoments57715.lean)

Let \(T_{q,X}=\prod_{\ell\in\mathcal S_X}(2-g_\ell-g_\ell^{-1})\) on the primitive real Mordell–Weil space, with \(g_\ell\) the Artin class of \(\mathfrak l\). Its eigenvalues are positive there, so its self-adjoint logarithm is defined. If \(B_q\) is the primitively projected Heegner point, the logarithmic height sum is \(\langle (\log T_{q,X})B_q,B_q\rangle/(2\widehat h(B_q))\), with the height norm convention \(\langle B_q,B_q\rangle=\widehat h(B_q)\). The primitive space has one copy of each exact-order character by the Mordell–Weil module calculation. For every \(\ell\) the primitive \(n_\ell\)-th roots therefore occur with multiplicity \(\varphi(n)/\varphi(n_\ell)\); their differences from one have product of absolute values \(p\). Hence the unweighted mean of \(\tfrac12\log T_{q,X}\) is exactly \(\sum_{\ell\in\mathcal S_X}\log p/\varphi(n_\ell)=o(1)\). This accounts for the normalized trace without using any estimate on the point. [Mordell–Weil module in the genus tower](congruent-heegner-genus-tower-57715.md#integral-calculation)

By the smoothed-prime implication for \(W_q\), a bound of order \(O(\log\log X)\) for the point statistic together with a lower limit strictly above \(1\) after division by \(\log\log X\) would force rank four. The constants \(1\) and \(2\) correspond to analytic order two and four in the smoothed statistic. The exact determinant and the local limits give no such lower bound on the point statistic. [Smoothed-prime implication](congruent-heegner-pro13-height-moments-57715.md#a-sufficient-growth-bound-on-the-global-height-ratio)

## What a one-sided growth bound would imply

Suppose the eventual lower limit for the point statistic divided by \(\log\log X\) is strictly greater than \(1\). The logarithmic identity gives \(U(x)\ge c\log\log x\) for all large \(x\) and some \(c>3/4\), where \(U(x)=\sum_{\ell\in\mathcal S_x}\log(1-r_\ell)\). This one-sided bound would imply that either \(E_{57715}\) has analytic rank four, or the genus product \(L(E_{57715},s)L(E_{37},s)\) has a real zero \(s_0>1\) with no zeros to its right. No such lower bound is proved here.

For the implication, let \(\sigma_0\) be the abscissa of absolute convergence of \(\int_1^\infty U(x)x^{-1-w}\,dx\). Eventual positivity and the lower bound give \(\sigma_0\ge0\). Hasse's bound gives \(\sigma_0\le1/2\). The analytic identity of the preceding note holds in \(\Re w>\sigma_0\) by continuation from \(\Re w>1/2\), using
\[
F(w)=w\int_1^\infty U(x)x^{-1-w}\,dx,
\qquad S(1+w)=\exp(-2F(w)-2J(w)-2\Delta(w)).
\]
Here \(J\) and \(\Delta\) are holomorphic for \(\Re w>0\). The two analytic cases are as follows.

- If \(\sigma_0=0\), the earlier inert Euler factor and the estimates for \(J\) and \(\Delta\) give \(F(w)=(r/2-1/4)\log(1/w)+O(1)\) as \(w\to0^+\). Integrating the one-sided bound gives \(F(w)\ge c\log(1/w)+O(1)\), so \(r=4\).
- If \(\sigma_0>0\), the nonnegative Laplace transform has a singularity at the real point \(\sigma_0\), so \(S(1+\sigma_0)=0\). Otherwise a local logarithm of \(S\) would continue \(F\) across that point, with \(J,\Delta\) analytic there. The exponential expression gives no zeros for \(\Re w>\sigma_0\), and the other Euler factors in the genus product are nonzero for \(\Re s>1\) by absolute convergence and the local bounds. If the real zero has multiplicity \(b\), the same expression gives \(F(\sigma_0+u)=(b/2)\log(1/u)+O(1)\) as \(u\to0^+\). In particular the exceptional case has a different smoothing scale, determined by the positive abscissa.

For the Laplace singularity, omit a compact interval so that \(U(e^t)\ge0\). At a real point \(a>\sigma_0\), the Taylor coefficients of the remaining Laplace transform at \(a-u\), as a function of \(u\), are the nonnegative moments \(\int t^j e^{-at}U(e^t)\,dt/j!\). If the transform were analytic near \(\sigma_0\), choose \(a\) close enough to \(\sigma_0\) that the Taylor disk extends left of \(\sigma_0\). Summing the positive terms at a real \(u>a-\sigma_0\) inside that disk and using monotone convergence would give convergence of the Laplace integral at \(a-u<\sigma_0\), a contradiction. Thus an independent exclusion of positive-offset real zeros, together with the one-sided height bound, would suffice. [Definitions and analytic continuation of \(J,\Delta,S\)](congruent-heegner-pro13-height-moments-57715.md#a-sufficient-growth-bound-on-the-global-height-ratio)

## A single two-scale lower bound suffices without a zero-free hypothesis

Let \(Z_q(Y)=\sum_{\ell\in\mathcal S_Y}\mathbb E_{\nu_q}\log|1-\psi(\mathfrak l)|\) for \(Y\le X\), and take \(x_q=\lfloor\sqrt X\rfloor\). The following single inequality would imply rank four, without an upper bound on \(Z_q\) or a separate exclusion of real zeros:
\[
\boxed{\liminf_{q\to\infty}
\frac{2Z_q(x_q)-Z_q(x_q^2)}{\log\log x_q}>1.}
\]
The inequality remains to be proved. It concerns a signed difference of two logarithmic height dressings of the same global point. Both cutoffs lie in the uniform range, so the preceding calculation gives \(Z_q(Y)=U(Y)+\tfrac14\log\log Y+C+o(1)\) at each cutoff. Thus the boxed bound gives \(V(x)\ge c\log\log x\) for large \(x\) and some \(c>3/4\), where \(V(x)=2U(x)-U(x^2)\). Every sufficiently large integer occurs as \(x_q\), since \(X\) increases in increments tending to zero. Between successive integer cutoffs for \(x\), at most \(2\lfloor x\rfloor+1\) integers enter the prime sum at \(x^2\). Their individual terms are \(O(1/\lfloor x\rfloor)\) by Hasse's bound, so the change is \(O(1)\). Therefore the lower bound holds for all large real \(x\).

Write \(F_V(w)=w\int_1^\infty V(x)x^{-1-w}\,dx\) in its half-plane of convergence. For \(\Re w>1\), substitution gives \(F_V(w)=2F(w)-F(w/2)\). By the Euler identities, this is
\[
-\log S(1+w)+\tfrac12\log S(1+w/2)+A(w),
\]
where \(A(w)=-2J(w)+J(w/2)-2\Delta(w)+\Delta(w/2)\) is holomorphic on \(\Re w>0\). The signs of the two logarithms are opposite. Let \(\beta\) be the supremum of positive real parts of zeros of \(S(1+w)\), or zero if there are none. Let \(\sigma_V\) be the abscissa of convergence of the Laplace integral. The one-sided lower bound makes the function eventually nonnegative and gives \(\sigma_V\ge0\).

If \(\beta>0\), a zero \(z\) with \(\Re z\) sufficiently close to \(\beta\) gives a pole at \(w=2z\) in the meromorphic derivative of the displayed expression. Its residue is half the multiplicity of the zero. This pole cannot cancel, since \(S(1+w)\) has no zero there, and \(A\) is holomorphic. By taking real parts arbitrarily close to \(2\beta\), one obtains \(\sigma_V\ge2\beta\). The displayed expression has a holomorphic branch in \(\Re w>2\beta\), since both functions inside its logarithms are nonzero there. If \(\sigma_V>2\beta\) it would continue the positive Laplace transform at its real abscissa, contradicting the preceding Taylor-moment argument. Thus \(\sigma_V=2\beta\). At that point the same argument forces a real zero of \(S(1+w/2)\), as the first factor remains nonzero. For \(w\to2\beta^+\) the displayed expression now tends to \(-\infty\), because the coefficient of the second logarithm is positive. But the transform of an eventually nonnegative function is bounded from below on that real approach, the compact initial interval contributing a bounded term. This contradiction proves \(\beta=0\).

With \(\beta=0\) the same continuation argument gives \(\sigma_V=0\). The central expansion of the continued split product gives the earlier coefficient \(r/2-1/4\) in \(F(w)\), on the logarithmic branch continued through real \(w>0\). The difference at the two scales preserves that coefficient:
\[
F_V(w)=\left(\frac r2-\frac14\right)\log(1/w)+O(1),\qquad w\to0^+.
\]
Integrating the one-sided lower bound for \(V\) gives a coefficient at least \(c>3/4\). Hence \(r=4\). The same argument shows that a proof of the boxed inequality would also constrain every zero of the genus product on the right of the center. This is a strong arithmetic target even though it is phrased as a single lower bound.
