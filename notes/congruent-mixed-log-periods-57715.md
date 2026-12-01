# Mixed logarithmic periods on the fixed CM curve

Let $E_d:y^2=x^3-d^2x$ for $d=57715$ and put $M=4d$. The second complex derivative has an absolutely convergent expansion in derived mixed logarithmic periods on the single auxiliary curve $E_0:Y^2=4X^3-4X$. All its required convolution powers can be built from just the $Y$ coordinate of $E_0$ and the rational function with the signed CM torsion divisor. The unweighted second logarithmic moment of that function, in contrast, can be evaluated exactly and loses the signs of the torsion divisor.

## An inverse Laplacian from a rational coordinate

Work on $T=\mathbb C/(\mathbb Z+i\mathbb Z)$ with Haar measure of mass one, and use $z\mapsto\Omega z$ to identify $T$ with $E_0(\mathbb C)$, where $\Omega$ is the positive real period. The source weights $W$ and $\widehat W$ are those in the Gaussian model. Let $G$ be the mean-zero Green potential with Fourier coefficient $\widehat W(k)/(4\pi^2|k|^2)$ at $k\ne0$, and put $U=\partial_xG$. The source is supported at the signed torsion points $-r/M$ with $W(r)\ne0$. Its rational function $f$ with this divisor and $f(O)=1$ satisfies
\[
G=-\frac{1}{2\pi}\log|f|,\qquad
U=-\frac{1}{2\pi}\partial_x\log|f|.
\]
There is no mean constant here because $f(-P)=1/f(P)$ by its divisor and normalization. The Fourier support of both functions consists only of pairs with both coordinates odd. On that support define $D$ to act by $|k|^2/2$, so $D=\Delta_+/(8\pi^2)$ there. The folded Gaussian formula, rescaled to this torus, gives
\[
(D^tU)(0)=-\frac{M}{\pi}L(E_d,1-t)\qquad(\Re t<-1/2),
\]
by absolute convergence. Indeed $k=(a-b,a+b)$ has $|k|^2/2=a^2+b^2$, and the factor of $M/\pi$ comes from the four Gaussian unit orientations in the real gradient. The existing heat continuation also gives this identity near $t=0$, in particular $U(0)=0$. [Fourier normalization and reflection](congruent-57715-log-laplacian.md#fourier-coefficients-of-the-source) · [Rational torsion divisor and its logarithmic derivative](congruent-57715-torsion-samples.md#the-principal-divisor-and-a-rational-slope)

Let $g$ be the basic mean-zero Green function with $\Delta_+g=\delta_0-1$, and put $h(z)=4g(z)-g(2z)$. The source of $h$ is $4[O]-\sum_{P\in E_0[2]}[P]$, which equals $-\operatorname{div}(Y)$ since $Y$ has a triple pole at $O$ and a simple zero at each of the three other 2-torsion points. Thus
\[
h=\frac1{2\pi}\left(\log|Y|-\int_T\log|Y|\right).
\]
This is the multiplication formula for the torus Green function, here with no theta factor left over. If $k$ is not divisible by two in both coordinates, the Fourier coefficient of $g(2z)$ at $k$ is zero, so $\widehat h(k)=1/(\pi^2|k|^2)$. If $k$ is divisible by two and nonzero the two terms cancel. Consequently convolution with
\[
b=\pi\left(\log|Y|-\int_T\log|Y|\right)
\]
acts as $B=D^{-1}$ on the relevant Fourier modes. This uses the normalized Haar convolution. [Related division-function and Green identities](https://www.math.nagoya-u.ac.jp/~furusho/paper/BFK.pdf#page=27)

For $j\ge1$, define a mixed logarithmic period as a function of the translation $w$ by
\[
C_j(w)=\int_{T^j}\log|f(w-z_1-\cdots-z_j)|
\prod_{\nu=1}^j\log|Y(z_\nu)|\,dz_1\cdots dz_j .
\]
Write $C_0(w)=\log|f(w)|$. The logarithms are in every finite $L^p(T)$, and $\partial_x\log|f|$ is in $L^p(T)$ for $p<2$ because its singularities are simple poles. Repeated convolution of the absolute values of the $Y$ logarithms is in $L^3$ by Young's inequality. Hölder's inequality with exponents $3,3/2$ then gives absolute convergence for the derivative integral at every $w$, and translation continuity in $L^{3/2}$ shows that it is the continuous derivative of $C_j$. Since $\log|f|$ has zero mean, the mean term of $b$ can be dropped at every stage of the convolution. It follows that
\[
\boxed{\pi^j\,\partial_x C_j(0)=2M\,L(E_d,1+j)\qquad(j\ge0).}
\]
For $j\ge1$ this follows directly from the absolutely convergent Fourier calculation of $D^{-j}U(0)$. For $j=0$ it is the central-value identity. The formula involves two fixed rational functions and the algebraic group law, regardless of $j$. It is an additive logarithmic period on a complex elliptic curve, rather than the usual Haar mean on a multiplicative torus. [Higher logarithmic Mahler moments in the multiplicative setting](https://arxiv.org/abs/0908.0171)

The kernel can also be written using other CM division functions. For a nonzero Gaussian integer $\beta$ of norm $q_\beta>1$, put $h_\beta=q_\beta g-g\circ[\beta]$. The degree-zero divisor $q_\beta[O]-\sum_{P\in\ker[\beta]}[P]$ becomes principal after multiplication by $r_\beta=1$ or $2$, since the group sum of the kernel is killed by two. Choose a rational function $f_\beta$ with divisor the negative of that multiple. The convolution kernel $(8\pi^2/q_\beta)h_\beta$ is then $4\pi/(r_\beta q_\beta)$ times the mean-zero $\log|f_\beta|$. If every supported frequency lies outside $\bar\beta\mathbb Z[i]$, this kernel acts as $B$ on $U$. The condition holds if $q_\beta$ has a prime factor dividing $d$, by the conductor mask, or if $4\mid q_\beta$, since a sum of two odd squares is $2\bmod8$. Moreover
\[
h_{\beta\gamma}=q_\gamma h_\beta+h_\gamma\circ[\beta].
\]
Under the same condition the second summand acts as zero by convolution on $U$, since its frequencies are in $\bar\beta\mathbb Z[i]$. Thus the mixed periods can be evaluated with compatible division functions of arbitrarily large degree without changing the operator. This identity is archimedean. An independent comparison of these normalized logarithmic convolutions with an ordinary $p$-adic realization would be needed to use the Selmer computation. [Division functions on a CM elliptic curve](https://www.math.nagoya-u.ac.jp/~furusho/paper/BFK.pdf#page=27)

The norm-two isogeny $[1+i]$ illustrates the divisibility condition. Its kernel consists of $O$ and $(0,0)$, and $h_{1+i}$ is $(4\pi)^{-1}$ times the mean-zero $\log|X|$. Every supported frequency is divisible by $1-i$, so convolution with this function is zero on $U$. Applying the division identity with $\beta=\gamma=1+i$ shows that $B$ instead acts by convolution with $(\pi/2)\log|X\circ[1+i]|$, with its mean removed. Direct addition on $E_0$ gives $X([1+i]P)=(X(P)^2-1)/(2i X(P))$. The logarithm is $2\log|Y|-2\log|X|-\log8$, in agreement with the kernel $\pi\log|Y|$ after dropping the mean and the term that annihilates $U$.

## Convergent Newton series at the center

For $n\ge0$ put
\[
b_n=\sum_{j=0}^n(-1)^j\binom nj L(E_d,1+j)
=-\frac{\pi}{M}((I-B)^nU)(0).
\]
These coefficients decay faster than any power of $n$ for the fixed curve. The localization argument is as follows. Let $\rho=|k|$ and multiply the function $ik_1/\rho^2$ by a smooth radial cutoff that is zero for $\rho$ near or below $1$, and one for $\rho\ge\sqrt2$. This does not affect the relevant Fourier coefficients. The remaining multiplier for the $n$-th coefficient is $(1-2/\rho^2)^n$. On $\rho\ge2$, every derivative of total order $\ell$ of the product is bounded by
\[
C_\ell\rho^{-1-\ell}(1+n/\rho^2)^\ell e^{-c n/\rho^2}.
\]
On the intervening compact annulus its derivatives are exponentially small as $n$ grows because the cutoff starts strictly above $1$. The phase of each signed source term is $e^{2\pi i k\cdot r/M}$ with $r/M\ne0$ in $T$. Summation by parts $\ell$ times in a coordinate where this phase is nontrivial replaces the multiplier by its $\ell$-th finite difference and divides by a fixed nonzero power of $1-e^{2\pi i r_i/M}$. The differenced series is absolutely summable. A lattice sum using the derivative bound, split at $\rho=\sqrt n$ and then into dyadic shells, is $O_\ell(n^{(1-\ell)/2})$ for $\ell>1$. On dyadic shells inside $\sqrt n$ the exponential dominates the inverse powers of the radius; outside $\sqrt n$ the power $\rho^{-1-\ell}$ suffices. Bounded shifts for the finite differences do not change these estimates. The same argument holds uniformly in a neighborhood of zero disjoint from the torsion sources and after any fixed number of spatial derivatives, increasing $\ell$ to absorb those derivatives. Summation by parts, initially as an equality of distributions, therefore proves the claimed pointwise estimates.

On a supported frequency the scalar binomial identity gives $D^{-z}=\sum_{n\ge0}(-1)^n\binom zn(I-B)^n$. On each compact set of $z$ the binomial factors grow at most polynomially in $n$, by the product formula. Summing that bound against $(1-2/|k|^2)^n$ grows at most polynomially in $|k|$, which proves convergence against smooth test functions. The just-proved local rapid convergence extends the identity pointwise at the origin and gives
\[
L(E_d,1+z)=\sum_{n\ge0}(-1)^n\binom zn b_n
\]
locally uniformly throughout the complex plane. One can also verify equality first in the right half-plane from the absolutely convergent Dirichlet series, then extend by holomorphy. In particular, with $H_n=\sum_{j=1}^n1/j$,
\[
\sum_{n\ge1}\frac{b_n}{n}=0,\qquad
\boxed{L''(E_d,1)=2\sum_{n\ge2}\frac{H_{n-1}}{n}
       \sum_{j=0}^n(-1)^j\binom nj
                 \frac{\pi^j}{2M}\partial_x C_j(0).}
\]
The first equality uses exact $L'(E_d,1)=0$. The second follows either from $(-1)^n\binom zn=-(z/n)\prod_{i=1}^{n-1}(1-z/i)$ or by squaring the logarithm series. A truncation at $n=N$ has error $O_A(N^{-A})$ for each fixed $A$. The constants depend on the curve and on $A$. This convergence statement does not give a small uniform error at low $N$ for this large conductor. [Newton expansions of zeta and Dirichlet series](https://arxiv.org/abs/math/0611332) · [Lean logarithm coefficient identity](../CongruentLogPeriods.lean)

## A single-parameter resolvent of the logarithmic convolution

An alternative expression uses the same kernel without increasing the number of integration variables in an individual term. For $x>0$ set
\[
R(x)=-\frac{\pi}{M}[(I+xB)^{-1}U](0)
=-x\sum_{m\ge1}\frac{a_m}{m(m+x)} .
\]
Here $a_m$ are the coefficients of the weight-two newform $f_d$ of $E_d$. The first identity with the series follows by subtracting the value at $x=0$, which is zero by Tunnell. The remaining Fourier series converges absolutely and can be folded in the same Gaussian coordinates. The function also satisfies the Laplace identity
\[
R(x)=\int_0^\infty e^{-xy}f_d(iy/(2\pi))\,dy .
\]
Subtract the integral at $x=0$ before inserting the Fourier series. The interchange is then justified by $|e^{-xy}-1|\le xy$ and $\sum |a_m|/m^2<\infty$.

Write $\alpha=2\pi/\sqrt{\operatorname{cond}(E_d)}$. Fricke reflection and the positive sign give a second absolutely convergent formula
\[
R(x)=2\alpha\sqrt{x}\sum_{m\ge1}\frac{a_m}{\sqrt m}
              K_1(2\alpha\sqrt{mx}).
\]
Indeed reflection replaces the newform integrand by $\alpha^2y^{-2}\sum_m a_m e^{-m\alpha^2/y}$, and the Laplace integral of each term is the displayed Bessel factor. For fixed $x>0$ its exponential decay in $\sqrt m$ gives absolute convergence. The $m=1$ term shows that $R(x)\sim\sqrt{\pi\alpha}\,x^{1/4}e^{-2\alpha\sqrt x}$ as $x\to\infty$, whereas the first series gives $R(x)=-xL(E_d,2)+O(x^2)$ near zero. In particular $R$ is negative near zero and positive for sufficiently large $x$. [Modified Bessel integral](https://dlmf.nist.gov/10.32) · [Large-argument expansion](https://dlmf.nist.gov/10.40.E2)

The Mellin transform of the Laplace identity is $\Gamma(s)\Gamma(1-s)L(E_d,1-s)$ for $0<\Re s<1$. The endpoint bounds on $R$ extend its Mellin integral across $s=0$. Using $L(E_d,1)=L'(E_d,1)=0$ gives
\[
\int_0^\infty R(x)\frac{dx}{x}=0,\qquad
L''(E_d,1)=2\int_0^\infty R(x)\log x\,\frac{dx}{x}.
\]
This is an equivalent logarithmic cancellation with a single real variable and the same algebraic convolution kernel. If $R$ had just one sign change at $x_0$, its second integral would be strictly positive after replacing $\log x$ by $\log(x/x_0)$, using the first identity. The endpoint signs are opposite and $R$ is analytic on the positive axis, so it has an odd, finite number of sign changes. Consequently exact vanishing of $L''(E_d,1)$ requires at least three sign changes of this resolvent. The endpoint signs and the first integral alone leave the second integral undetermined.

## The exact ordinary second logarithmic moment

Parseval gives a separate evaluation of the unweighted moment. The explicit Gaussian Fourier coefficient is $-iM\chi_4(k_1)\mathbf1_{k_2\ \mathrm{odd}}\chi_d(|k|^2)$. Hence
\[
\int_T (\log|f|)^2
=\frac{M^2}{4\pi^2}
\sum_{\substack{k_1,k_2\text{ odd}\\(|k|^2,d)=1}}\frac1{|k|^4}
=\frac{M^2}{4\pi^2}\zeta_{\mathbb Q(i)}(2)
\prod_{\mathfrak q\mid 2d}\left(1-(\mathrm N\mathfrak q)^{-2}\right).
\]
For the last equality substitute $k=(a-b,a+b)$. Then $a,b$ have opposite parity and $|k|^2=2(a^2+b^2)$. The factor $1/4$ in the squared denominator cancels the four choices of generator of each Gaussian ideal. The excluded primes are exactly the primes above $2d$. Since $5,17,97$ split and $7$ is inert, the expression simplifies to
\[
\frac{d^2}{2}\,L(2,\chi_{-4})(1-7^{-4})
\prod_{\ell\in\{5,17,97\}}(1-\ell^{-2})^2.
\]
It is strictly positive and uses the support of the Fourier source without using its signs. The same loss occurs for the entire translation autocorrelation of $\log|f|$, whose Fourier coefficients are the absolute squares of its coefficients. The mixed periods above retain the phase through the translation derivative at zero. Their weighted cancellation is the remaining condition for the fixed-curve rank comparison.
