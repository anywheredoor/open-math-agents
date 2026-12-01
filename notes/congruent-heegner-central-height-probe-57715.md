# Reconstructing the untwisted central derivative from Heegner heights

For \(E=E_{57715}\), there is a sequence of explicit self-adjoint group-ring operators on the primitive Heegner point in the \(13\)-power tower whose normalized height pairings recover \(L''(E,1)\). Using the two conductors \(q\) and \(q^2\) cancels the first Fourier correction and gives a convergence error \(O((\log q)^{-6/5})\). The reconstruction uses a Mellin kernel and holds without any information on the other complex zeros. The unresolved step is the vanishing of the limit. [Uniform Fourier formula in the actual tower](congruent-heegner-pro13-height-moments-57715.md#the-height-fourier-estimate)

## Linear recovery of prime-power coefficients

Keep the genus field \(F\), \(p=13\), \(q=13^m\), and the height-weighted measure \(\nu_q\) on exact-order characters. For an odd split prime \(\ell\nmid 2pD_F\), choose a prime \(\mathfrak l\) over it. Write \(a_j=a_{\ell^j}(E)\), with \(a_0=1\) and \(a_{-1}=0\), and let \(\mu_j=R_{\mathfrak l^j}(1/2)\) denote the limiting height Fourier coefficient. The local diagonal inverse is the simple exact identity
\[
a_j=a_{j-2}+(\ell+1)\ell^{j-1}\mu_j\qquad(j\ge1).
\]
Indeed, the local diagonal ratio is \(\ell^{-j}(a_j-a_{j-2})/(1+\ell^{-1})\), with the genus sign absorbed into the trace of \(E\). The two conjugate choices of \(\mathfrak l\) have the same ratio.

Define a real trigonometric polynomial \(P_{\ell,j}(z)\) on \(|z|=1\) by \(P_{\ell,-1}=0\), \(P_{\ell,0}=1\) and
\[
P_{\ell,j}(z)=P_{\ell,j-2}(z)+(\ell+1)\ell^{j-1}\Re(z^j).
\]
For the other rational primes use the fixed coefficient \(P_{\ell,j}=a_{\ell^j}(E)\), which can be read directly from the corresponding Euler factor of the Gaussian CM model. For \(n=\prod \ell^j\) let \(P_n(\psi)\) be the product, evaluating each variable at \(\psi(\mathfrak l)\). Its modes correspond to primitive ideals of norm at most \(n\) and coprime to \(2pD_F\), using the conjugate prime for a negative power. Its Fourier coefficient \(\ell^1\) norm is at most \(\sigma_1(n)\). At split primes the sum is exactly \(1+\ell+\cdots+\ell^j\), by the recurrence and nonnegative Fourier weights. At the other primes it follows from the elementary Satake bound \((j+1)\ell^{j/2}\le\sigma_1(\ell^j)\), with the imprimitive factors at bad primes easier. [The CM model for the fixed local coefficients](congruent-rank-four-57715.md#independent-fourier-enclosure) · [Lean check of the prime-power normalization](../HeegnerHeightMoments57715.lean)

Put \(c_q=\log Y_q+c_F\) in the notation of the uniform Fourier formula. For \(n\le q^{1/7872}\), it gives
\[
\mathbb E_{\nu_q}P_n=a_n(E)+\frac{d_n}{c_q}+O\big(\sigma_1(n)(\log q)^{-6/5}\big).
\]
Here \(d_n\) is obtained by replacing each Fourier monomial by \(R_{\mathfrak a}'(1/2)\) instead of the value \(R_{\mathfrak a}(1/2)\), and is independent of \(q\). The main term is exactly multiplicative by the recurrence and the factorization of diagonal ratios at fixed primes. The derivatives are uniformly bounded in \(\mathfrak a\) by Cauchy's estimate on \(|s-1/2|\le1/8\). On that disk the multiplicative formula gives \(R_{\mathfrak a}(s)=O_\epsilon((\mathrm N\mathfrak a)^{-3/8+\epsilon})\), by the same finite Euler product bound as on the vertical contour. In particular \(|d_n|\ll\sigma_1(n)\).

## Mellin pairing and cancellation between conductors

Let \(c=\sqrt{32\cdot57715^2}/(2\pi)\), \(\Lambda(E,s)=c^s\Gamma(s)L(E,s)\), and put
\[
V(z,x)=\int_x^\infty e^{-u}\big((u/x)^z+(u/x)^{-z}\big)\,du.
\]
Folding the completed Mellin integral at the Fricke point, using the sign \(+1\), gives the entire function identity
\[
\Lambda(E,1+z)/c=\sum_{n\ge1}\frac{a_n(E)}n V(z,n/c).
\]
For any fixed compact set of \(z\), the kernels are bounded by \(O(e^{-n/(2c)})\) as \(n\to\infty\), so the series converges locally uniformly. This follows by bounding both powers on that compact set by \((u/x)^B\) for fixed \(B\), with \(u\ge x\). The derivative kernel at zero is \(\partial_z^2 V(0,x)=2\int_x^\infty e^{-u}\log^2(u/x)\,du\). [Mellin normalization and root sign](congruent-rank-four-57715.md#independent-fourier-enclosure)

For a finite calculation one can cut the sum at \(n\le\lfloor(\log q)^2\rfloor\). Set
\[
\mathcal H_q(z)=\mathbb E_{\nu_q}\sum_{n\le\lfloor(\log q)^2\rfloor}\frac{V(z,n/c)}nP_n(\psi).
\]
Each summand is a normalized Hermitian height pairing on the single primitive point \(B_q\). More precisely, the real trigonometric monomial \(\Re(\psi(g)^j)\) acts as \((g^j+g^{-j})/2\) on the point, and Fourier orthogonality gives the claimed expectation. At complex \(z\) the pairing is extended linearly in the coefficients. Throughout the stated cutoff the norm bound for the ideals is met for all sufficiently large \(q\). The sum of all Fourier errors is \(O((\log q)^{-6/5})\), locally uniformly in \(z\), since \(\sum_n \sigma_1(n)|V(z,n/c)|/n\) is locally uniformly bounded. The same bound with the exponential tail makes truncation negligible, including for the series with \(d_n\). Thus for the entire function \(\mathcal D(z)=\sum_{n\ge1}d_n V(z,n/c)/n\),
\[
\mathcal H_q(z)=\Lambda(E,1+z)/c+\mathcal D(z)/c_q+O((\log q)^{-6/5}).
\]
Since \(c_q=2\log q+\mathrm{const}\), the combination \(2\mathcal H_{q^2}-\mathcal H_q\) cancels the first correction up to \(O((\log q)^{-2})\). Cauchy's formula transfers the locally uniform error to the second derivative. The exact central value and first derivative are zero, so the completion factors do not change the normalized second derivative. Therefore
\[
\boxed{2\mathcal H_{q^2}''(0)-\mathcal H_q''(0)=L''(E,1)+O((\log q)^{-6/5}).}
\]
This is equivalent to weak BSD for the curve if the left side can be bounded by \(O((\log q)^{-6/5})\), or simply shown to tend to zero. A bound on zeros elsewhere in the strip is unnecessary for this implication. The available arithmetic primitivity and divisibility determine the lattice and the scalar multipliers of the nontrivial components. They do not bound this particular signed pairing. [Integral primitive points after cubic division](congruent-heegner-relative-bsd-57715.md#an-integral-point-after-cubic-division)

The [two-prime covariance calculation](congruent-heegner-mellin-signs-57715.md) gives quantitative positive and negative mass bounds for the second-derivative statistic, including after an arbitrary subtraction of the exact zero central-value statistic.
