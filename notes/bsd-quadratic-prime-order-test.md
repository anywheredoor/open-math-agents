# A finite prime-order test from a quadratic twist

Let \(E/\mathbf Q\) be modular, let \(\chi\) be a nontrivial quadratic character, and put \(E_0=E\), \(E_1=E^\chi\). Outside the finite set \(S\) of primes bad for either curve or ramified in \(\chi\), the Fourier coefficients of the twist are \(\chi(n)a_n\). Write \(r_0,r_1\) for their complex central orders. A ratio of finite sums from primes in the class \(\chi(\ell)=-1\) converges to \(r_0-r_1\) without a zero-free assumption. For \(E=E_{57715}\) take \(\chi\) from \(\mathbf Q(\sqrt{1649})\), the field accounting for the Mordell–Weil lattice enlargement in the earlier computation. The companion is \(E_{35}\) with \(r_1=0\), so the ratio converges to two or four. [The quadratic field and companion](congruent-kummer-prime-sectors-57715.md) · [Point lattice calculation](congruent-kummer-lattices-57715.md)

## The projected logarithmic derivative

Put \(L_j(s)=L_S(E_j,s)\), \(D(s)=L_0(s)L_1(s)\) and

\[
 B_-(s)=-\frac12\left(\frac{L_0'(s)}{L_0(s)}-\frac{L_1'(s)}{L_1(s)}\right).
\]

For \(\Re s>3/2\), the coefficient of \(\ell^v\) in \(B_-\) is \(t_{\ell,v}\log\ell\) if \(\ell\notin S\), \(\chi(\ell)=-1\), and \(v\) is odd, and zero otherwise. Here \(t_{\ell,v}=\alpha_\ell^v+\beta_\ell^v\), where \(\alpha_\ell+\beta_\ell=a_\ell=\ell+1-\#E(\mathbf F_\ell)\) and \(\alpha_\ell\beta_\ell=\ell\). The local comparison follows from the twist of both roots by \(\chi(\ell)\). Thus the sum has no prime-square term. Since removal of Euler factors does not change the central order, locally

\[
 -2\delta B_-(1+\delta)=r_0-r_1+O_E(\delta).
\tag{1}
\]

The positive real \(\delta\) can be chosen sufficiently small so neither function vanishes there. This follows by factoring out each central zero.

The incomplete completions \(F_j(s)=\Gamma(s)L_j(s)\) are entire. Indeed they are the usual entire completions times a conductor exponential and a finite product of local Euler polynomials. In the difference \(B_-\), the two gamma logarithmic derivatives cancel exactly. Consequently

\[
 \Gamma(s)^2D(s)=F_0(s)F_1(s),\qquad
 \Gamma(s)^2D(s)B_-(s)=-\tfrac12\big(F_0'(s)F_1(s)-F_0(s)F_1'(s)\big).
\tag{2}
\]

Both quantities are entire, including at the poles of \(\Gamma\). With the sum of the two logarithmic derivatives, the gamma derivative would appear as an additional term. [Wiles's official problem description](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)

## A cutoff whose Mellin transform matches both gamma factors

For \(1\le \sigma\le5/4\), take two independent gamma random variables \(U,V\) of shape \(\sigma\) and scale one, and define

\[
 \Phi_\sigma(y)=\Pr(UV\ge y)\qquad(y>0).
\]

Fubini gives, for \(\Re u>0\),

\[
 \widehat\Phi_\sigma(u)=\frac{\Gamma(\sigma+u)^2}{u\,\Gamma(\sigma)^2}.
\tag{3}
\]

The weight also satisfies \(0\le\Phi_\sigma(y)\le 2^{\sigma+1}e^{-\sqrt y/2}\). In fact \(UV\ge y\) implies \(U\ge\sqrt y\) or \(V\ge\sqrt y\), and \(\mathbb E e^{U/2}=2^\sigma\). The cutoff can be evaluated by a one-dimensional positive integral using the upper incomplete gamma function.

Let \(D(s)=\sum_m d_m m^{-s}\) and \(D(s)B_-(s)=\sum_n e_n n^{-s}\) in absolute convergence. For \(X\ge1\), form the two smoothed sums

\[
 Z(X,\sigma)=\sum_m \frac{d_m}{m^\sigma}\Phi_\sigma(m/X),\qquad
 N(X,\sigma)=\sum_n \frac{e_n}{n^\sigma}\Phi_\sigma(n/X).
\tag{4}
\]

For either sum, Mellin inversion uses the corresponding entire function in (2) times \(X^{s-\sigma}/((s-\sigma)\Gamma(\sigma)^2)\), integrated on a line \(\Re s>3/2\). Move the line to \(\Re s=-A\) for a positive integer \(A\ge3\). The only possible pole crossed is \(s=\sigma\). The residue is \(D(\sigma)\) or \(D(\sigma)B_-(\sigma)\), respectively, with the product interpreted by continuation.

For \(\Re s=-A\), the ordinary completion reflects each \(F_j\) to its full Dirichlet series at \(2-s\), multiplied by \(\Gamma(2-s)\), a conductor power, and the deleted local polynomials. The last two factors are bounded in modulus by \(C^{A+1}\) for a curve-dependent \(C\), and the series is bounded by absolute convergence. For real \(x>0\), rotating the defining gamma integral through angle \(\pm\pi/4\) gives

\[
 |\Gamma(x+it)|\le 2^{x/2}\Gamma(x)e^{-\pi |t|/4}.
\]

The sign of the rotation is chosen to agree with that of \(t\). The same bound on a fixed-radius circle about \(-A+it\) supplies by Cauchy's inequality a bound for \(F_j'\) with \(\Gamma(A+3)\) and constants of the same form. Stirling's formula and polynomial growth of the uncompleted modular \(L\)-functions on fixed strips justify the vanishing of the horizontal contour integrals. The total remainder in each sum is bounded by \(X^{-A} C^{A+1}(A+2)!^2\), uniformly in \(\sigma\). Choosing \(A\) to be a sufficiently small constant times \(\sqrt X\) therefore gives

\[
 Z(X,\sigma)=D(\sigma)+O(e^{-c\sqrt X}),\qquad
 N(X,\sigma)=D(\sigma)B_-(\sigma)+O(e^{-c\sqrt X})
\tag{5}
\]

with some \(c>0\). The exponent arises from one gamma factor per elliptic curve in the product.

## Finite cutoffs and arithmetic data

Fix \(b>0\) and let \(\delta_j=e^{-j}\), \(\sigma_j=1+\delta_j\), \(X_j=j^{2+b}\) and \(M_j=\lceil j^{4+2b}\rceil\), for integers \(j\ge2\). Truncate both sums (4) at \(M_j\), denoting the results by \(Z_j,N_j\). Both coefficient sequences have fixed polynomial growth from Hasse's bound, multiplicativity and convolution. Thus the tails in (4) are bounded by a polynomial in \(X_j,M_j\) times \(\exp(-c'\sqrt{M_j/X_j})\) for a fixed \(c'>0\). This follows by factoring half the exponential cutoff at \(M_j\) and bounding the sum with the remaining half by a fixed power of \(X_j\). By (5) the overall errors are \(O_k(e^{-kj})\) for every fixed \(k\). Since \(D(1+\delta_j)\) has order \(r_0+r_1\), division by it costs only a fixed power of \(e^j\), even when its leading coefficient is small. Therefore

\[
 \boxed{\displaystyle -2e^{-j}\frac{N_j}{Z_j}=r_0-r_1+O(e^{-j}).}
\tag{6}
\]

All point counts used in this test are through \(M_j=O(j^{4+2b})\). The constants and the first reliable index can depend on the curve and twist, including the separation of the center from nearby zeros. If a bound on \(r_0+r_1\) is given, larger curve-dependent constants in \(X_j\asymp j^2\), \(M_j\asymp j^4\) also suffice, by making the two exponential errors decay faster than \(e^{-j(r_0+r_1+2)}\).

The numerator is a finite sum over odd powers of primes with \(\chi(\ell)=-1\), convolved with \(d_m\). Its coefficients have a stronger support restriction. The local generating series for \(D\) at such a prime is

\[
 D_\ell(T)=\big((1+\ell T^2)^2-a_\ell^2T^2\big)^{-1}.
\]

It is even. The local summand of \(B_-\) at the same prime is

\[
 a_\ell\log\ell\,T(1-\ell T^2)D_\ell(T).
\tag{7}
\]

This follows by taking the difference of the two local logarithmic derivatives and combining their denominators. Consequently \(e_n=0\) unless \(n\) has exactly one prime with \(\chi(\ell)=-1\) to an odd exponent. If \(n=\ell^{2k+1}m\) with that unique prime and \(\ell\nmid m\), then

\[
 e_n=d_m a_\ell\log\ell\,[T^{2k}](1-\ell T^2)D_\ell(T)^2.
\]

Equations (6) and (7) recover the central-order comparison with all logarithm terms supported in a single quadratic class. The denominator and cofactors also use the symmetric local polynomials of the other class. A fixed rational elliptic curve always admits a quadratic twist with nonzero central value by Friedberg–Hoffstein, so the construction can recover the analytic order of any rational elliptic curve in this way. [Quadratic-twist nonvanishing](https://annals.math.princeton.edu/1995/142-2/p04)

## A test using only comparisons of integers

For \(E_{57715}\), replace \(\delta_j\) by \(2^{-j}/\log 2\), which preserves (6) with error \(O(2^{-j})\). This normalization puts the decision threshold in the same units as the prime logarithms. For each \(n\le M_j\) choose a rational approximation \(w_{j,n}\) to \(n^{-1-\delta_j}\Phi_{1+\delta_j}(n/X_j)\) with absolute error at most \(2^{-j^2}\). This step is finite. The defining positive gamma integrals have bounded tails by exponential estimates and can be enclosed by quadrature on compact intervals, with a separate integrable bound at zero. Tightening the enclosure gives a rational of the stated accuracy without any equality test on the real weights.

Put \(\widetilde Z_j=\sum d_m w_{j,m}\) and write \(\widetilde N_j=\sum_{\ell} q_{j,\ell}\log\ell\) using the integer coefficients in (7); each \(q_{j,\ell}\) is rational. Both replacements preserve the error in (6) by polynomial growth of the coefficients. For each \(j\) with \(\widetilde Z_j\ne0\), the test \(-2\delta_j\widetilde N_j/\widetilde Z_j>3\) is equivalent to

\[
 \operatorname{sgn}(\widetilde Z_j)
 \left(-2^{1-j}\sum_{\ell}q_{j,\ell}\log\ell-3\widetilde Z_j\log2\right)>0.
\]

Clear all the positive rational denominators in this linear form and move every negative exponent to the other side. The resulting test compares two integers, each a product of powers of primes. The prime two is excluded from the projected sum, and the coefficient of \(\log2\) is nonzero when \(\widetilde Z_j\ne0\), so unique factorization precludes equality of the products. The order is four if and only if the inequality holds along an unbounded set of indices, and then it holds for every sufficiently large index. The eventual denominator is nonzero by the same relative error estimate as in (6).

This gives a finite arithmetic representation of every individual test. Its eventual sign still depends on the signed point-count coefficients. One finite value near four can occur in the rank-two branch when the two nearby zeros are close to the center. The lattice and Sha factors from the base change do not by themselves determine the eventual sign. [The two possible nearby zeros](congruent-heat-collision-57715.md) · [Lean algebraic checks](../BSDQuadraticPrimeOrder.lean)

For this curve the positive and negative prime contributions each have an explicit main term of order \(\sqrt X\), even after any fixed finite Galois refinement of the sector. Their signed difference is exponentially smaller in the test index. [The two prime masses](bsd-prime-test-sign-masses-57715.md)

At the exact center the functional equations instead give a fixed Bessel-weighted formula. After integrating on the entire scale axis, the higher powers and finite local corrections each have zero integral, leaving a pure-prime term. [Reflected formula and the escaping contribution](bsd-reflected-prime-bessel-57715.md)
