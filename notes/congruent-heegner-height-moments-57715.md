# Recovering split-prime Frobenius traces from complex Heegner heights

Let \(d=57715\), \(E_j:y^2=x^3-j^2x\), \(D=-37d=-2135455\), \(F=\mathbb Q(\sqrt D)\) and \(p=13\). Use the unramified genus character \(\chi\) of \(F(\sqrt{-d})/F\), and let \(f\) be the level-32 form of \(E_1\). Both 2 and 13 split in \(F\). The genus factor at the trivial ring-class character is \(L(E_d,s)L(E_{37},s)\). The companion has a simple zero, so the third derivative of this product at 1 is \(3 L''(E_d,1)L'(E_{37},1)\). [The genus tower and base factorization](congruent-heegner-genus-tower-57715.md)

For \(q=p^m\) write \(G_q=\operatorname{Pic}(\mathbb Z+q\mathcal O_F)\) and average over the characters \(\psi\) of exact conductor \(q\). The variable in this note is unitarily normalized, so \(\mathcal L_\psi(s)=L(f\times\chi\psi,s)\) has center \(1/2\). For a fixed primitive integral ideal \(\mathfrak a\) prime to \(2pD\), define
\[
H_q(\mathfrak a)=\mathbb E_{\psi\,\mathrm{primitive}}\overline{\psi(\mathfrak a)}\,\mathcal L_\psi'(1/2).
\]
Here primitive for the ideal means that no rational integer greater than one divides it. Gross–Zagier identifies each derivative in the average with the Hermitian Néron–Tate norm of the corresponding character-weighted Heegner point, times an explicit common factor at each \(q\). The local normalizations depend only on the ring conductor and the fixed modular parametrization in this setup. Consequently ratios of the \(H_q\) are ratios of finite Fourier coefficients of actual heights. For any good odd prime \(\ell\ne p\) split in \(F\), with \(\ell\nmid D\), and a prime \(\mathfrak l\mid\ell\), the limit is
\[
\boxed{\lim_{m\to\infty}\frac{H_{p^m}(\mathfrak l)}{H_{p^m}((1))}
=\frac{\chi(\mathfrak l)a_\ell(E_1)}{\ell+1}
=\frac{a_\ell(E_d)}{\ell+1}.}
\]
In the last equality, the restriction to \(F\) of the quadratic character of \(\mathbb Q(\sqrt{-d})\) is \(\chi\), and the sign of a twist by \(-1\) does not change this CM form. The average uses only nontrivial ring-class characters and involves the complex first derivative at each one. [Cai–Shu–Tian, Theorem 1.1](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=5)

## Exact diagonal and the smoothing

Write \(\eta=(D/\cdot)\), \(\lambda_n=a_n(E_1)/\sqrt n\) and \(A=\mathrm N\mathfrak a\). For \(m\ge2\), let \(Y_q=32|D|q^2/(2\pi)^2\). The completed Rankin function is, up to a constant, \(Y_q^s\Gamma(s+1/2)^2\mathcal L_\psi(s)\). It has sign \(-1\) for all the characters under consideration, by the split Heegner hypothesis at level 32 and conductor prime to 32. In the convergent region the Euler factors give
\[
\mathcal L_\psi(s)=L^{(2p)}(2s,\eta)
 \sum_{(\mathfrak b,p)=1}\chi(\mathfrak b)\psi(\mathfrak b)\lambda_{\mathrm N\mathfrak b}(\mathrm N\mathfrak b)^{-s}.
\]
The removed local factors are correct at the split supercuspidal prime 2 and at the two split primes of exact conductor \(q\) over 13. The exact formula for \(\mathcal L_\psi'(1/2)\) is twice this sum at the center with weight \(V(k^2\mathrm N\mathfrak b/Y_q)\) on its double expansion over \(k,\mathfrak b\), where the \(k\)-coefficient is \(\eta(k)/k\) for \((k,2p)=1\), and
\[
V(x)=\frac1{2\pi i}\int_{(2)} e^{w^2}\Gamma(1+w)^2x^{-w}\frac{dw}{w^2}.
\]
Indeed moving the line across zero gives the derivative of the normalized completion. The odd functional equation gives the other half with the same weight. For every \(B>0\), \(V(x)\ll_B x^{-B}\), by taking the line \(\Re w=B\). [Ring-class Dirichlet series and central derivative weights](https://www.math.uni-bielefeld.de/vanorder/R1.pdf#page=7)

Primitive character orthogonality gives the exact multiplier
\[
\frac{p\,\boldsymbol 1_{[\mathfrak b]_q=[\mathfrak a]_q}-
\boldsymbol 1_{[\mathfrak b]_{q/p}=[\mathfrak a]_{q/p}}}{p-1}.
\]
This uses \(|G_q|/|G_{q/p}|=p\) and subtracts the characters that factor through \(G_{q/p}\). On either class condition the genus weight is the same \(\chi(\mathfrak a)\). A fixed basis of \(\mathfrak a^{-1}\) has norm form \(A\mathrm N(x+\beta y)=Ax^2+Bxy+Cy^2\) with discriminant \(D\). Such a basis with first element 1 exists because \(\mathfrak a\) is primitive. In the class at conductor \(Q\), equal to \(q\) or \(q/p\), the ideals are of the form \(\mathfrak a(x+\beta Qy)\), up to the two units, with the indicated coprimality condition. In fact \(\mathfrak b\mathfrak a^{-1}=(\alpha)\) with \(\alpha\) a rational unit modulo \(Q\) in \(\mathcal O_F\otimes\mathbb Z_p\). Since \(p\nmid A\), the fixed basis is locally a basis of \(\mathcal O_F\) and the coefficient on \(\beta\) is divisible by \(Q\). The line \(y=0\) therefore consists precisely of \(k\mathfrak a\) with \(k>0\), \((k,p)=1\), at either conductor. It appears with combined coefficient one. [Quadratic forms in a specified ring class](https://arxiv.org/pdf/1410.4915#page=15)

The Dirichlet series on that line is
\[
D_{\mathfrak a}(s)=\chi(\mathfrak a)A^{-s} L^{(2p)}(2s,\eta)
\sum_{(k,p)=1}\lambda_{Ak^2}k^{-2s}.
\]
For the unit ideal the last sum is \(L^{(2p)}(2s,\operatorname{Sym}^2 f)/\zeta^{(2p)}(4s)\), since the even-power Satake generating factor at \(z=\ell^{-2s}\) is \((1+z)/((1-\alpha_\ell^2z)(1-\beta_\ell^2z))\) and even indices at 2 have zero coefficient. For \(A=\ell\), the odd-power generating factor is \(\lambda_\ell/((1-\alpha_\ell^2z)(1-\beta_\ell^2z))\). In particular,
\[
D_{\mathfrak l}(s)=\chi(\mathfrak l)\frac{\lambda_\ell\ell^{-s}}{1+\ell^{-2s}}D_{(1)}(s).
\]
Both functions are holomorphic on \(\Re s>1/4\). The symmetric square of \(f\) is the direct sum of the quadratic CM character and a weight-two unitary Hecke character induced from \(\mathbb Q(i)\); their values at 1 are nonzero by Hecke's nonvanishing theorem. The omitted factors at the good prime \(p\) are nonzero, and \(D_{(1)}(1/2)\ne0\). Shifting the line for the diagonal integral to \(\Re w=-1/8\) yields its exact main term
\[
2D_{\mathfrak a}(1/2)\log Y_q + 2D_{\mathfrak a}'(1/2)-4\gamma D_{\mathfrak a}(1/2)+O_{\mathfrak a}(Y_q^{-1/8}),
\]
for the two ideals in the boxed formula. Here \(\gamma\) is Euler's constant. The Euler relation also gives this formula for every fixed primitive \(\mathfrak a\) by finitely many local factors, which are holomorphic in the same region. [Hecke nonvanishing at \(\Re s=1\)](https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1980%2C%203pp%5D---On%20nonvanishing%20of%20L-functions.pdf)

## A logarithmic bound for the other rows

The shifted convolution estimate for non-dihedral forms cannot be applied directly to \(f\). Instead the CM zero coefficients save a power of a logarithm in an upper-bound sieve. Put \(g(\ell)=|λ_\ell|+1/16\), \(g(\ell^k)=k+1\) for \(k\ge2\), and extend multiplicatively. This majorizes \(|\lambda_n|\) by the Satake bound and has the required divisor-function bounds. For \(y\ne0\) the polynomial
\[
P(X)=AX^2+B QyX+C Q^2y^2
\]
has negative discriminant \(D Q^2y^2\). Its content divides the fixed \(A\), and removing the content changes the majorant by at most a fixed factor. For each degree-one interval with \(|X|\le H\) and \(H\ge Q|y|\), apply Henriot's Corollary 2 after translating into two intervals with endpoints of order \(H\). The translated polynomial has coefficient norm \(O_A(H^2)\), so the uniformity condition holds with \(\delta=1/4\). At primes \(\ell\nmid 2ApDy\) the root count of the polynomial is \(\rho_\ell=1+\eta(\ell)\). The excluded Euler factors and discriminant factor together cost \(O_{A,\varepsilon}(|y|^\varepsilon)\), since each is \(1+O(1/\ell)\) and the set of possible exceptional primes lies in \(2ApDy\). The resulting bound is
\[
\sum_{|x|\le H}|\lambda_{P(x)}|
\ll_{\mathfrak a,\varepsilon}H|y|^\varepsilon\exp\Big(\sum_{\ell\le H}\frac{(g(\ell)-1)(1+\eta(\ell))}{\ell}\Big).
\]
The product form in Corollary 2 keeps the root-count factor on the majorant at the good primes. The erratum assumes each polynomial is primitive and includes the leading coefficient in the exceptional set. Here the fixed content is removed first, and the new leading coefficient still divides \(A\). [Henriot, Corollary 2](https://arxiv.org/pdf/1102.1643#page=7) · [Erratum](https://doi.org/10.1017/S0305004114000280)

The two distinct quadratic fields \(F\) and \(\mathbb Q(i)\) are disjoint. Primes split in both carry one quarter of the harmonic prime mass, whereas primes split in \(F\) carry one half. At primes inert in \(\mathbb Q(i)\), \(\lambda_\ell=0\). At primes split in both fields the absolute CM trace has average \(4/\pi\). One can obtain this by applying the Hecke prime ideal theorem to the powers of the normalized CM character over \(\mathbb Q(i)\), also twisted by \(\eta\circ\mathrm N\), and approximating \(|2\cos\theta|\) by trigonometric polynomials. For each nonzero power the infinity type is nontrivial, including after the finite twist. The zeroth power gives the density factor. Partial summation therefore makes the logarithm of the product above
\[
\left(\frac2\pi+\frac1{16}-1+o(1)\right)\log\log H.
\]
In particular it is bounded above by \(-\tfrac14\log\log H+O(1)\). [Hecke characters and the angular prime ideal theorem](https://arxiv.org/pdf/1705.07498#page=10)

Finally \(P(x)\asymp_{\mathfrak a} x^2+Q^2y^2\), by positive definiteness. Split the \(x\)-axis into the interval \(|x|\le Q|y|\) and the dyadic regions \(2^{j-1}Q|y|<|x|\le 2^jQ|y|\) for \(j\ge1\). The factor \(P(x)^{-1/2}\) cancels the interval length in the sieve estimate. In each region \(k^2P(x)/Y_q\gg_{\mathfrak a,p} k^2 4^j y^2\), since \(Q=q\) or \(q/p\). The bound on \(V\) gives absolute summability over \(j,y,k\), including the coefficient \(1/k\). Thus the rows \(y\ne0\) are \(O_{\mathfrak a}((\log q)^{-1/4})\). This proves the asserted limit and in fact gives the constant term of the moment with error tending to zero.

## The joint distribution at any finite set of split primes

Use the heights as nonnegative weights on the primitive characters, divided by their sum. For each split prime \(\ell\) in a fixed finite set, choose one prime \(\mathfrak l\mid\ell\) and evaluate these characters at \(\mathfrak l\). The resulting probability distributions on the product of circles converge weakly to the product of the densities below, normalized with Haar probability measure:
\[
\frac{|1-a_\ell(E_d)z/\ell+z^2/\ell|^{-2}}
{\displaystyle\int_{|u|=1}|1-a_\ell(E_d)u/\ell+u^2/\ell|^{-2}\,du}.
\]
Indeed, for an arbitrary integer vector of Fourier indices choose the products of powers of \(\mathfrak l\) for positive indices and of \(\overline{\mathfrak l}\) for negative indices. Conjugation of an ideal gives the inverse ring class since the product is a rational ideal prime to \(p\). This gives a primitive ideal for every index vector. The diagonal asymptotic makes its Fourier coefficient the product of the associated local diagonal ratios. At a single prime write \(x=1/\ell\) and \(j\ge0\) for the absolute index. The \(j\)-th Fourier coefficient of the unnormalized density is
\[
\chi(\mathfrak l)^j\ell^{-j/2}\sum_{n\ge0}\lambda_{\ell^{n+j}}\lambda_{\ell^n}x^n
=\frac{\chi(\mathfrak l)^j\ell^{-j/2}}{1-x}\sum_{n\ge0}\lambda_{\ell^{2n+j}}x^n.
\]
The equality follows by expanding the Hecke relation \(\lambda_{\ell^{n+j}}\lambda_{\ell^n}=\sum_{i=0}^n\lambda_{\ell^{2n+j-2i}}\). Dividing by the coefficient at \(j=0\) gives the diagonal ratio. Trigonometric polynomial approximation gives weak convergence. For example the mode at \(\ell=89\) converges to \(-1/9\) since \(D\) is a nonzero square modulo 89 and \(a_{89}(E_d)=-10\). [Lean checks of the split prime and trace](../HeegnerHeightMoments57715.lean)

## A height-density formulation of the two possible complex orders

Let \(\rho_\ell\) denote the normalized limiting density for a split good prime outside \(2pD\). On the unit circle subtract its mean log and take the harmonic extension to the open disk. The resulting real harmonic function is
\[
u_\ell(z)=-2\log|1-a_\ell(E_d)z/\ell+z^2/\ell|.
\]
The denominator polynomial has no zero in the closed unit disk by Hasse's bound. Its log modulus is harmonic and has mean zero because its constant term is one. This also proves the formula directly by the Poisson integral. For real \(s>3/2\) the sum \(\sum_{\ell\,\mathrm{split}}u_\ell(\ell^{1-s})\) converges absolutely, and its exponential \(S(s)\) is the split-prime part of \(L(E_d,s)L(E_{37},s)\). At split good primes the two twists have the same trace, so the local factor is squared. This identifies the analytic continuation of the height-density expression via the product of the two \(L\)-functions and the following explicit inert factor.

At an inert good prime \(\ell\) of \(F\) outside \(2pD\), the two traces over \(\mathbb Q\) are negatives of each other. Their product factor is
\[
\big(1-(\lambda_\ell^2-2)\ell^{1-2s}+\ell^{2-4s}\big)^{-1}.
\]
Let \(I(s)\) be its product over these primes, which converges absolutely for \(\Re s>1\), and write \(v=2s-1\). The trace of \(\operatorname{Sym}^2 f\) in the unitary normalization is \(b_\ell=\lambda_\ell^2-1\), so the first inert term is \(\tfrac12(1-\eta(\ell))(b_\ell-1)\ell^{-v}\). Expanding the logarithms of the corresponding Euler products gives, for real \(s>1\) sufficiently close to 1,
\[
\log I(s)= \tfrac12\log\frac{L^{(2pD)}(v,\operatorname{Sym}^2 f)L^{(2pD)}(v,\eta)}{L^{(2pD)}(v,\operatorname{Sym}^2 f\otimes\eta)\zeta^{(2pD)}(v)}+R(v),
\]
with \(R\) real analytic near \(v=1\), by absolute convergence of the terms of degree at least two. The three numerator and denominator \(L\)-functions have nonzero finite values at 1. For the two symmetric squares this follows from their quadratic and Hecke-character decomposition, since \(\eta\) is distinct from the quadratic character of \(\mathbb Q(i)\). Only the zeta factor has a pole. Thus \(I(s)\sim c(s-1)^{1/2}\), \(c>0\), as \(s\to1^+\). Removing the finitely many Euler factors outside these two products has a nonzero analytic multiplier at 1.

The analytic continuation of \(S(s)\) to the real interval just above 1 therefore satisfies
\[
|S(s)|\asymp (s-1)^{r+1/2},\qquad r=\operatorname{ord}_{s=1}L(E_d,s)\in\{2,4\}.
\]
In this height formulation, weak BSD for the curve is equivalent to decay of order \(9/2\) for that continued density expression. The finite-dimensional asymptotics were proved for each fixed test ideal. They give neither this decay nor a prime sum which converges at the central point. To use the height formulation for vanishing one needs arithmetic control as the set of primes grows, or an independent height identity for the continued expression.

There is a separate test of a possible bound on real heights after division by a group-ring difference. If \(\nu_{q,\ell}\) is the height-weighted distribution at a fixed split prime, then for every integer \(k\ge1\),
\[
\liminf_{q\to\infty}\int_{|z|=1}|1-z|^{-2k}\,d\nu_{q,\ell}(z)=+\infty.
\]
For a finite cutoff, cap the integrand at a fixed \(M\) and use weak convergence against that continuous bounded function. The limiting density is positive at 1, so the integrals of the capped function tend to infinity as \(M\to\infty\). When the Fourier components of the Heegner points can be divided by \(\psi(\mathfrak l)-1\), this integral is the ratio of the total Hermitian height after \(k\) such divisions to the total before division. A positive mass at \(\psi(\mathfrak l)=1\) gives the same obstruction to division. In particular a uniformly bounded real height after three divisions cannot hold for the full primitive character family. This tests the real analogue of dividing the ordinary class by the cube of a local group-ring parameter. The previously computed integral cubic divisibility uses one ordinary branch over \(\mathbb Z_{13}\). [Integral cubic class](congruent-heegner-genus-tower-57715.md)
