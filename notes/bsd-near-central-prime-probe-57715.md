# A prime sum that isolates the four zeros nearest the center

For the rank-four curve \(E_0=E_{57715}\), a real weighted prime sum distinguishes the exact central collision from either possible splitting of the four zeros near \(s=1\). The weights are computable in both branches by a contour integral on which the denominator is bounded away from zero. The statistic uses only primes with \(\chi_{1649}(\ell)=-1\). Analytic rank four is equivalent to its liminf at integer logarithmic scales being nonnegative. The available arithmetic does not yet prove that sign.

## Removing the entire cluster from the weight

Use \(E_1=E_{35}\) and
\[
 F_j(z)=\Lambda(E_j,1+z)/c_j,\qquad c_j=\sqrt{N_j}/(2\pi),\qquad
 H(z)=F_0(z)F_1(z).
\]
Both functions are even and entire. Write \(F_0(z)=z^2 A(z^2)\), where \(A(x)=J(0,x)\) in the [collision calculation](congruent-heat-collision-57715.md). That calculation gives a unique simple real zero \(\eta\) of \(A\) in \(|x|<10^{-7}\), and \(|\eta|<(3.3\cdot10^{-12})^2\). Moreover \(A'(x)>482\) on the real interval \(|x|\le10^{-7}\). The exact value of \(\eta\) can be specified and approximated in either branch by
\[
 \eta=\frac{1}{2\pi i}\oint_{|x|=10^{-7}}x\,\frac{A'(x)}{A(x)}\,dx.
 \tag{1}
\]
The strict Rouché bound on this fixed circle provides a positive lower bound for \(|A|\) there. Equation (1) is valid at \(\eta=0\).

For the companion, \(c_1<40\) and the even reflected Mellin kernel for \(F_1\) satisfies \(|G_1(t)|\le 2c_1 e^{-t}\) for \(t\ge0\). This uses \(|a_{1,n}|\le2n\) and \(\sum_{n\ge1}n e^{-nw}\le w^{-2}\). Thus \(|F_1'(z)|\le4c_1(4/3)^2<300\) on \(|z|\le1/4\). Tunnell's formula gives \(F_1(0)=2\Omega_{35}\). On the positive real branch \(x\in[70,105]\), the integral of \(dx/(2y)\) alone is at least \(35/(2\cdot105^{3/2})>1/100\). The model is minimal since all prime exponents in its discriminant are below \(12\). In particular \(|F_1(z)-F_1(0)|<300\cdot10^{-7}\) for \(|z|\le10^{-7}\). This excludes a common zero there and gives \(F_1(\xi)>0\) for \(\xi\) real or purely imaginary with \(|\xi|\le3.3\cdot10^{-12}\), since \(F_1\) is even with real Taylor coefficients. [Companion Tunnell count](congruent-kummer-lattices-57715.md#the-isogeny-comparison-for-the-strong-formula)

Define an even entire multiplier
\[
 W(z)=\frac{H(z)}{z^2(z^2-\eta)}=\frac{A(z^2)}{z^2-\eta}F_1(z).
 \tag{2}
\]
All apparent poles are removable. The divided difference \((A(x)-A(\eta))/(x-\eta)\) is positive for real \(x\) between zero and \(\eta\), and has value \(A'(\eta)>482\) at \(\eta\). Hence \(W(0)>0\) in both branches, and \(W(\xi)>0\) at either square root \(\xi\) of \(\eta\). The weight retains a nonzero center even when the four zeros coincide.

## The real rapidly decreasing weight

Let \(Q\) be the even kernel with bilateral Laplace transform \(H(z)/z^2\) from the [reflected prime formula](bsd-reflected-prime-bessel-57715.md#an-integral-using-primes-alone-and-the-escaping-contribution). Use the convention \(\widehat Q(z)=\int e^{-zx}Q(x)\,dx\). Set
\[
 S_\eta(u)=\sum_{k\ge0}\frac{\eta^k u^{2k+1}}{(2k+1)!},\qquad
 K(x)=\int_{-\infty}^x S_\eta(x-y)Q(y)\,dy.
 \tag{3}
\]
Then \(K''-\eta K=Q\). If \(\eta\ne0\), the full-line version of the integral in (3) is zero because \(\widehat Q(\xi)=\widehat Q(-\xi)=0\), using \(S_\eta(u)=(e^{\xi u}-e^{-\xi u})/(2\xi)\). If \(\eta=0\), the full-line integral is zero since \(\int Q=\int yQ(y)dy=0\). The latter first moment vanishes by evenness. Thus for \(x\ge0\) one can use the negative of the integral over \(y\ge x\). The same statements hold after differentiating in \(x\), using \(S_\eta(0)=0\).

The two tail representations give \(K,K'=O(\exp(-c e^{|x|/2}))\) with some \(c>0\). This follows from the bound for \(Q\) and \(|S_\eta(u)|+|S_\eta'(u)|\le(1+|u|)\exp(|\eta|^{1/2}|u|)\). Integrating the differential equation by parts gives \(\widehat K=W\) and \(\widehat{K'}=zW(z)\). The formula for \(S_\eta\) in (3) makes real evaluation continuous across \(\eta=0\), with no division by the small zero separation.

## Evaluating the prime sum by residues

Retain the prime measure \(\mu=\sum_{\ell}a_{0,\ell}(\log\ell)/\ell\,\delta_{\log\ell}\) over \(\ell\notin\{2,5,7,17,97\}\) with \(\chi_{1649}(\ell)=-1\). Its transform \(M(z)\) continues to \(\Re z>-1/6\) as
\[
 M(z)=b-\tfrac12\left(F_0'(z)/F_0(z)-F_1'(z)/F_1(z)\right)-\widehat\nu(z),
 \tag{4}
\]
where \(b=\frac12\log(c_0/c_1)\) and \(\nu\) contains the omitted prime powers and bad factors. The absolute convergence of \(\int e^{\delta u}|d\nu(u)|\) for \(0<\delta<1/6\) gives a uniform bound for \(\widehat\nu\) on each closed strip in \(\Re z>-1/6\).

The real statistic
\[
 U(t)=(\mu*K')(t)
 =\sum_{\ell}\frac{a_{0,\ell}\log\ell}{\ell}\,K'(t-\log\ell)
 \tag{5}
\]
has transform \(zW(z)M(z)\) on \(\Re z>1/2\). The convolution and inversion are absolutely convergent there. In the continuation to \(\Re z>-1/6\), every pole outside the cluster is canceled by the corresponding zero of \(W\). The central pole is always canceled by \(z\). At \(\eta\ne0\), the only remaining poles are the simple poles at \(z=\pm\xi\), with residues \(\mp \xi W(\xi)/2\). The rank-four branch has no remaining pole.

Inverting on \(\Re z>1/2\) and moving the line to \(\Re z=-1/12\) gives
\[
 U(t)=
 \begin{cases}
 O(e^{-t/12}), & \eta=0,\\
 -\dfrac{\xi W(\xi)}2(e^{\xi t}-e^{-\xi t})+O(e^{-t/12}), & \eta\ne0 .
 \end{cases}
 \tag{6}
\]
For the line shift, multiply the logarithmic derivatives in (4) by the numerator of (2) before estimating. The only meromorphic denominators that remain are the displayed cluster polynomial. All resulting expressions on the horizontal segments and the new vertical line decay exponentially in \(|\Im z|\), using the two gamma factors and polynomial growth of the uncompleted modular \(L\)-functions and their derivatives on fixed strips. The terms from \(\nu\) have the same decay. This gives a finite uniform integral on the new line and justifies the stated error without any hypothesis on the other zeros.

For real \(\xi=\sqrt\eta>0\), the main term in (6) is strictly negative for \(t>0\) and tends to \(-\infty\). For \(\eta<0\), put \(\xi=i\gamma\) with \(\gamma>0\). The term is \(\gamma W(i\gamma)\sin(\gamma t)\). For each sufficiently large \(k\), choose an integer \(n_k\) nearest to \((3\pi/2+2\pi k)/\gamma\). Since \(\gamma<1\), the sine is at most \(-1/2\) on these samples. Consequently the liminf along integer scales is strictly negative in either split branch.

For \(t=n\in\mathbb N\), one may keep only the window \(e^n/(1+n)^4\le\ell\le e^n(1+n)^4\). The discarded contribution is \(O_A(e^{-An})\) for every fixed \(A>0\). On the upper tail the bound for \(K'\) gives \(O(\exp(-c\sqrt{\ell}\,e^{-n/2}))\). Factor half this exponential at the cutoff, where the exponent is at least \(c(1+n)^2/2\), and sum the remaining bound using Hasse and comparison with the integral over all integers. That sum is at most exponential times polynomial in \(n\). On the lower tail, \(t-\log\ell\ge4\log(1+n)\), so the other decay bound for \(K'\) supplies \(O(\exp(-c(1+n)^2))\) uniformly, and the sum of prime coefficient magnitudes up to \(e^n\) is \(O((1+n)e^{n/2})\) by Hasse. Altering the two endpoints by bounded multiplicative factors preserves these estimates. Thus for the resulting finite sums \(U_n\),
\[
 \boxed{\quad L''(E_{57715},1)=0\quad\Longleftrightarrow\quad
                    \liminf_{n\to\infty}U_n\ge0.\quad}
 \tag{7}
\]
Every sum uses a finite prime range and the real weights (1)–(3), which can be approximated from modular coefficients to any desired precision. The missing input is a proof of the one-sided bound in (7). The argument uses the four-zero count and gives the criterion in both branches. [Lean checks of the residue combination and signs](../BSDNearCentralPrimeProbe.lean)

## A one-sided test in density

Let \(D_N=N^{-1}\#\{1\le n\le N:U_n<-1/n\}\). In the collision branch, the exponential rate in (6) gives \(D_N\to0\). In the real split branch, \(D_N\to1\). In the imaginary split branch, each full period in \(t\) contains an interval of length \(2\pi/(3\gamma)\) on which \(\sin(\gamma t)\le-1/2\). Each interval contains at least \(2\pi/(3\gamma)-1\) integers, and for sufficiently large \(n\) all these integers satisfy \(U_n<-1/n\) by (6). Counting only complete periods gives \(\liminf_N D_N\ge 1/3-\gamma/(2\pi)>1/4\). This argument permits any real frequency \(0<\gamma<3.3\cdot10^{-12}\).

It would therefore suffice to show \(\liminf_N D_N<1/4\). This needs a one-sided bound only for a suitable fraction of the scales. A second possible estimate is \(N^{-1}\sum_{n\le N}U_n^2\to0\). In the imaginary split branch this mean square tends to \(\gamma^2 W(i\gamma)^2/2>0\) by summing the geometric progression with multiplier \(e^{2i\gamma}\) in \(\sin^2(\gamma n)=(1-\cos(2\gamma n))/2\). In the real split branch it diverges, and in the collision branch it tends to zero. Neither estimate currently follows from the point counts or known arithmetic rank.

## The mean square requires correlations of distinct primes

The contribution from equal primes to \(U_n^2\) is \(n\|K'\|_2^2/2+o(n)\). In fact, for the selected primes,
\[
 \sum_{\ell\le X}\frac{a_{0,\ell}^2}{\ell}\log\ell=\frac X2+o(X).
\]
The split Frobenius class in \(\mathbf Q(i,\sqrt{1649})\) with \(\chi_{1649}=-1\) has density \(1/4\). On this class the squared normalized trace has angular mean \(\int_0^{2\pi}4\cos^2\theta\,d\theta/(2\pi)=2\), and the inert primes have trace zero. This is the second angular moment of the [fixed-sector prime theorem](bsd-prime-test-sign-masses-57715.md).

For \(V(v)=K'(v)^2\), apply partial summation with \((\log x)V(n-\log x)/x\). The main term is
\[
 \tfrac12\int_2^\infty \frac{\log x}{x}V(n-\log x)dx
 =\tfrac n2\|K'\|_2^2+o(1),
\]
since \(K\) is even by uniqueness of the bilateral transform, \(V\) is even, and its tails decay superexponentially. For the prime-counting error, the integral of \(x\) times the absolute derivative of the test function is \(O(1+n)\), by substituting \(v=n-\log x\) and using integrable first moments of \(V,V'\). On a fixed bounded \(x\)-interval the weight and its derivative tend to zero faster than any exponential in \(n\). The error is therefore \(o(n)\) by the \(o(X)\) in the prime theorem. Restricting to the window in (7) changes the diagonal by \(O_A(e^{-An})\), as each prime summand in (5) is uniformly bounded and the discarded absolute sum has that bound.

The diagonal alone contributes \(N\|K'\|_2^2/4+o(N)\) to the mean square. In the two bounded branches, the distinct-prime terms must cancel this entire term of order \(N\). A proof by a mean square estimate requires that cancellation together with control of what remains at order one.

A separate product-weighted pair sum restricts both primes to near the square root of their product and has an exact limit proportional to \(L''(E,1)^2\). Its equal-prime contribution is a fixed multiple of the same square. [Balanced semiprime limit](bsd-balanced-semiprimes-57715.md)
