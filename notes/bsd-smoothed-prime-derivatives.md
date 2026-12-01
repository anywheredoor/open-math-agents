# A smoothed prime formula for central derivatives

For an elliptic curve \(E/\mathbf Q\), suppose the complex derivatives of \(L(E,s)\) at \(1\) vanish through order \(k-1\), where \(k\ge1\). A smoothed sum supported on individual primes recovers the \(k\)-th derivative with factor \(1-1/(2k)\). The remaining \(1/(2k)\) comes from prime squares. With a suitable fixed cutoff, the prime sum can use only factors \(n=\ell m\) with \(m\le 2(\log X)^5\). For the rank-four test curve \(E_{57715}\), the known exact order-zero and order-one vanishings give the case \(k=2\).

## The finite coefficient identity

Write \(L(E,s)=\sum_{n\ge1} a_n n^{-s}\) in its half-plane of absolute convergence. At a good prime \(\ell\), let \(\alpha_\ell,\beta_\ell\) be the roots of \(T^2-a_\ell T+\ell\) and put \(b_{\ell^j}=(\alpha_\ell^j+\beta_\ell^j)\log\ell\). At a multiplicative prime use the one surviving root \(a_\ell=\pm1\), and at an additive prime use zero. Set \(b_d=0\) for all other \(d\). Taking the logarithmic derivative of the Euler product and multiplying by the original series gives the exact coefficient identity

\[
 a_n\log n=\sum_{d\mid n} b_d a_{n/d}.
\]

For a smooth cutoff \(\Phi\) on the positive real axis, take \(\Phi(x)=1\) for \(x\le1\) and \(\Phi(x)=0\) for \(x\ge2\). Write

\[
 F_j(Y)=\sum_{m\ge1}\frac{a_m}{m}(\log m)^j\Phi(m/Y),\qquad
 H_j(d,X)=\sum_{i=0}^j\binom ji(\log d)^{j-i} F_i(X/d).
\]

All sums defining these functions are finite. Multiplying the coefficient identity by \((\log n)^{k-1}\Phi(n/X)/n\) and collecting divisors gives

\[
 F_k(X)=\sum_{d\le2X}\frac{b_d}{d}H_{k-1}(d,X).
\tag{1}
\]

For fixed \(\Phi\), the Mellin transform \(\widehat\Phi(u)=\int_0^\infty \Phi(x)x^{u-1}\,dx\) has a simple pole at \(0\) with residue \(1\). Integration by parts writes it as \(-u^{-1}\int_1^2\Phi'(x)x^u\,dx\), which is rapidly decreasing on fixed vertical strips away from the pole. By Mellin inversion,

\[
 F_j(Y)=\frac1{2\pi i}\int_{(\sigma)}
   \widehat\Phi(u)(-1)^j L^{(j)}(E,1+u)Y^u\,du,\qquad \sigma>1/2.
\]

The modular functional equation gives polynomial growth of \(L^{(j)}\) on each fixed strip, so shifting past zero gives
\(F_j(Y)=(-1)^j L^{(j)}(E,1)+O_{E,\Phi,j,A}(Y^{-A})\) for any fixed \(A>0\). For \(j<k\) the constant term is zero by hypothesis. Also \(F_j(Y)=0\) for \(Y<1/2\), and \(F_j(Y)\) and \(YF_j'(Y)\) are uniformly bounded for \(j<k\), the latter by multiplying the integrand by \(u\). [Mellin functional equation for elliptic curves](https://people.math.ethz.ch/~kowalski/elliptic-curves-families.pdf#page=26)

## Prime squares and the constant

At good primes set \(t_\ell=(\alpha_\ell^2+\beta_\ell^2)/\ell=a_\ell^2/\ell-2\). The weighted prime number theorem gives

\[
 \sum_{\substack{\ell\le x\\\ell\ {\rm good}}}t_\ell\log\ell
 =-x+O_E(xe^{-c_E\sqrt{\log x}}).
\tag{2}
\]

For non-CM curves, the normalized symmetric-square trace is \(a_\ell^2/\ell-1\), so (2) is the fixed-degree case \(m=2\) of Thorner's estimate together with the prime number theorem. For a CM curve, at split primes \(t_\ell\) is the sum of the values of the squared unitary Hecke character on the two prime ideals above \(\ell\). This character has infinite order, so its prime-ideal sum has the same error and zero main term. The inert prime ideals of the CM field have norm \(\ell^2\) and contribute \(O(\sqrt{x}\log x)\) to the prime-ideal comparison. At inert rational primes \(t_\ell=-2\), giving the displayed main term by the quadratic Dirichlet prime number theorem. Primes of bad reduction affect neither assertion. [Thorner, Proposition 2.1](https://arxiv.org/pdf/2002.10450#page=4) · [Prime ideals and infinite-order CM characters](https://people.math.harvard.edu/~pspark/linnik.pdf#page=3)

The contribution from \(d=\ell^2\) in (1) is

\[
 \sum_\ell \frac{t_\ell\log\ell}{\ell}
 \sum_{j=0}^{k-1}\binom{k-1}j (2\log\ell)^{k-1-j} F_j(X/\ell^2),
\]

apart from finitely many bad-prime terms that decay as any power of \(X\). Apply partial summation in (2) to the weight given by the inner sum divided by \(\ell\). On \([X^{1/4},\sqrt{2X}]\), that weight and its derivative are \(O(\log^{k-1}(2X)/\ell)\) and \(O(\log^{k-1}(2X)/\ell^2)\), by the uniform bounds on \(F_j,YF_j'\). Below \(X^{1/4}\) the weight gives negligible contributions using the decay of \(F_j(X/\ell^2)\). The resulting error is \(O(e^{-c'\sqrt{\log X}})\) for some \(c'>0\), absorbing fixed powers of \(\log X\). With \(Y=X/\ell^2\), the main integral is

\[
 -\frac12\sum_{j=0}^{k-1}\binom{k-1}j
   \int_0^\infty (\log X-\log Y)^{k-1-j} F_j(Y)\frac{dY}{Y}.
\tag{3}
\]

The Mellin transform of \(F_j(Y)\) with kernel \(Y^{-u}dY/Y\) is \((-1)^j\widehat\Phi(u)L^{(j)}(E,1+u)\), first by absolute convergence for \(\Re u>1/2\), then at \(0\) by the endpoint bounds. For \(j<k\) its expansion starts with

\[
 (-1)^j\frac{L^{(k)}(E,1)}{(k-j)!}\,u^{k-j-1}.
\]

Thus all terms in (3) containing a positive power of \(\log X\) vanish. The remaining moment is \((-1)^j L^{(k)}(E,1)/(k-j)\) for each \(j\), because \(-\log Y\) is the Mellin differentiation weight. The alternating binomial sum is \((-1)^{k-1}/k\), by integrating \((1-t)^{k-1}\) from 0 to 1. It follows that the prime-square contribution is

\[
 \frac{(-1)^k}{2k}\,L^{(k)}(E,1)+O(e^{-c'\sqrt{\log X}}).
\tag{4}
\]

[Lean verification of the alternating moment and the case \(k=2\)](../BSDSmoothedPrimeConstant.lean)

For \(d=\ell^v\), \(v\ge3\), use \(|b_d|\le2\sqrt d\,\log\ell\). There are \(O(D^{1/3}\log(2D))\) such prime powers in a dyadic block \(D\le d<2D\). The block contribution is \(O(D^{-1/6}\log^{k+1}(2D)\min(1,(D/X)^A))\). Summing the blocks for \(A>1/6\) bounds all higher powers by \(O(X^{-1/6}\log^{k+1}(2X))\). Combining this with (1) and (4) gives the prime formula

\[
 \sum_{\ell}\frac{a_\ell\log\ell}{\ell}
    \sum_{j=0}^{k-1}\binom{k-1}j(\log\ell)^{k-1-j}F_j(X/\ell)
 =
 \left(1-\frac1{2k}\right)(-1)^k L^{(k)}(E,1)
   +O(e^{-c''\sqrt{\log X}}).
\tag{5}
\]

For a fixed \(0<\eta<1/2\), all primes \(\ell\le X^{1-\eta}\) in (5) may be omitted at an error smaller than any prescribed power of \(X\). In this range use \(F_j(X/\ell)\ll_A X^{-A\eta}\) and Hasse's bound to sum the other factors. The retained primes are above \(\sqrt{2X}\) for large \(X\), so in the expanded prime sum \(\ell m\le2X\) the prime \(\ell\) occurs exactly once.

## A logarithmic bound for the cofactor

The cutoff can be chosen so the cofactor bound is polylogarithmic. Put \(b=\log 2\) and choose \(\Phi(e^y)\) to have derivative \(-h(y)\), where \(h(y)\) is a positive multiple of \(e^{-1/y-1/(b-y)}\) on \(0<y<b\), zero elsewhere, and \(\int h=1\). Its derivatives satisfy \(\|h^{(m)}\|_\infty\le C^{m+1}(m!)^2\). For the factor \(e^{-1/y}\), Cauchy's estimate on a circle of radius \(y/2\) gives \(m!(2/y)^m e^{-c/y}\). Maximizing in \(y>0\) bounds this by \(C^{m+1}(m!)^2\). The other factor follows by reflection, and the product bound follows from Leibniz's rule.

Integrating the Mellin integral by parts \(m\) times against \(e^{uy}\) bounds \(|\widehat\Phi(u)|\) on \(\Re u\le-1\) by \(C^{m+1}(m!)^2/|u|^{m+1}\). Take \(m\) proportional to \(\sqrt{|u|}\) with a sufficiently small fixed constant. Then \(|\widehat\Phi(-A+it)|\ll e^{-c\sqrt{A+|t|}}\) uniformly for \(A\ge1\).

For an integer \(A\ge2\), the modular functional equation bounds \(L^{(j)}(E,1-A+it)\) by \(C_{E,j}C_E^A(A+|t|+2)^{2A+1}\). To see the required uniformity, write \(u=-A+z\), \(|\Re z|\le1/4\), and factor

\[
 \frac{\Gamma(1-u)}{\Gamma(1+u)}
 =\frac{\Gamma(1-z)}{\Gamma(1+z)}
   \prod_{h=1}^{A}(h-z)\prod_{h=0}^{A-1}(z-h).
\]

The base quotient is \(O((1+|\Im z|)^{1/2})\) on this strip by Stirling's formula. The other \(L\)-factor of the functional equation is in the absolute-convergence region and the conductor contributes only \(C_E^A\). Cauchy's inequality on a circle of radius \(1/4\) supplies the stated bound for any fixed derivative. In the shifted Mellin integral the remaining integral is bounded by \(C^{A+1}(4A+3)!\), after substituting the square root of \(A+|t|\). Hence, for \(j<k\), the bound on \(F_j(Y)\) is \(Y^{-A}C^{A+1}(4A+3)!\). Choosing \(A\) a sufficiently small multiple of \(Y^{1/4}\) gives \(F_j(Y)=O(e^{-cY^{1/4}})\) for large \(Y\).

It follows that \(\ell\le X/(\log X)^5\) can be omitted from (5) with error smaller than every power of \(X\). Indeed \(F_j(X/\ell)\ll \exp(-c(\log X)^{5/4})\) there. The retained cofactors are at most \(2(\log X)^5\).

## Centering the logarithmic weight

There is a shorter version with smaller logarithmic weights in the retained sum. Define \(\Psi_k(t)=(\log t)^{k-1}\Phi(t)\) and

\[
 G_k(Y)=\sum_m \frac{a_m}{m}\Psi_k(m/Y).
\]

Its Mellin transform against \(Y^{-u}dY/Y\) is \(L(E,1+u)\widehat\Phi^{(k-1)}(u)\). The latter has no pole at zero, because the pole order \(k\) of \(\widehat\Phi^{(k-1)}\) is canceled by the assumed lower vanishings of \(L\). At zero its value is \((-1)^{k-1}L^{(k)}(E,1)/k\). The same contour estimates apply to \(G_k\). For the Gevrey bound on \(\widehat\Phi^{(k-1)}\) use Cauchy's estimate on a fixed-radius circle in \(\Re u\le-1\).

Apply the finite coefficient identity directly to \(\sum_n (a_n/n)\log n\,\Psi_k(n/X)\). Its Mellin integrand has \(-L'(E,1+u)\widehat\Phi^{(k-1)}(u)\), so its only residue in the shift is \((-1)^k L^{(k)}(E,1)\). The prime-square main term is \(-\tfrac12\int_0^\infty G_k(Y)\,dY/Y=(-1)^k L^{(k)}(E,1)/(2k)\). This gives

\[
 \sum_{\substack{\ell\ {\rm prime}\\ X/(\log X)^5<\ell\le2X}}
 \frac{a_\ell\log\ell}{\ell}G_k(X/\ell)
 =
 \left(1-\frac1{2k}\right)(-1)^k L^{(k)}(E,1)
 + O(e^{-c\sqrt{\log X}}).
\tag{6}
\]

All cofactor weights have \(|\log(\ell m/X)|=O(\log\log X)\) on this support. No explicit powers of \(\log X\) are needed in the prime test.

## The rank-four test

For \(E_{57715}\), the exact lower vanishings give \(k=2\), and Hasse–Weil central order is already either two or four. Formula (6) gives

\[
 \frac34L''(E_{57715},1)=
 \lim_{X\to\infty}\ \sum_{\substack{\ell\ {\rm prime}\\X/(\log X)^5<\ell\le2X}}
 \frac{a_\ell\log\ell}{\ell}
 \sum_{m\le 2(\log X)^5}
 \frac{a_m}{m}\log(\ell m/X)\Phi(\ell m/X).
\]

The inert primes vanish in this sum. The remaining test is a signed Gaussian prime sum with an explicit short cofactor weight. At the cost of using \(\ell>X^{1-\eta}\) instead, the cutoff may be taken piecewise polynomial with rational coefficients. On \([1,2]\) use one minus the integral of \(u^M(1-u)^M\) from \(0\) to \(x-1\), divided by its integral from \(0\) to \(1\). For any fixed \(\eta>0\), a sufficiently large finite \(M\) gives the required decay on a fixed shifted Mellin line. For integer \(X\) the retained expression is then a finite quadratic polynomial in logarithms of rational primes, with rational coefficients.

The prime number theorem for the squared traces evaluates (4). The first-power prime sum above still requires the signed estimate that would force its limit to zero. [Earlier exact lower vanishings and order alternatives](congruent-rank-four-57715.md#exact-central-value-and-the-remaining-derivative)

The same test after projecting onto Frobenius classes in a biquadratic division field produces a sector with zero limit and three sectors with a common limit. A further quadratic extension gives a nonnegative limit proportional to \(L''(E_{57715},1)^2\). [Frobenius-sector calculation](congruent-kummer-prime-sectors-57715.md)
