# Fixed-level critical values and the central order

Let $f$ be the normalized weight-two newform of a rational elliptic curve, with conductor $N$ and functional-equation sign $\epsilon$. Put $F(t)=f(it/\sqrt N)$ and
\[
H(z)=\Lambda_E(1+z)=\int_0^\infty t^z F(t)\,dt,\qquad
F(1/t)=\epsilon t^2F(t).
\]
The logarithmic cusp integral for $H^{(k)}(0)$ admits a fixed-level reconstruction using only critical values of cusp forms with rational Fourier coefficients. This uses the weight change in the eta construction of Goldfeld and the symmetry in Manin's treatment of logarithmic weights. [Goldfeld's weight deformation in Bruggeman–Choie–Diamantis, §9.4](https://webspace.science.uu.nl/~brugg103/notes/caf-12.pdf#page=84) · [Manin, §2.6](https://msp.org/ant/2010/4-8/ant-v4-n8-p06-s.pdf#page=23)

## Reconstruction with powers of a cusp form

Put $S(t)=\Delta(it/\sqrt N)\Delta(i\sqrt N\,t)$, where $\Delta=\eta^{24}$. The product has rational Fourier coefficients and is of weight 24 on $\Gamma_0(N)$. The transformation under inversion gives $S(1/t)=t^{24}S(t)$. Both $S(t)$ and $S(1/t)$ lie in $(0,1)$ since $\Delta(iy)=q\prod_{j\ge1}(1-q^j)^{24}$ with $0<q<1$. Write $S'=S(1/t)$.

For $m,n\ge0$ let $P_j=f(\Delta(\tau)\Delta(N\tau))^j$ with $j=m+n$. It is cuspidal of weight $2+24j$ at level $N$. Its Mellin completion, with factor $(\sqrt N/(2\pi))^s\Gamma(s)$, satisfies
\[
M_{m,n}:=\int_0^\infty F(t)S(t)^mS'(t)^n\,dt
=\Lambda_{P_{m+n}}(1+24n).
\]
The integer $1+24n$ is in the critical range $1,\ldots,1+24(m+n)$, so this is an ordinary modular-symbol period. Reflection gives $M_{n,m}=\epsilon M_{m,n}$.

Set $l_B(x)=\sum_{j=1}^B(1-x)^j/j$. For $0<x<y<1$, each summand in $l_B(x)-l_B(y)$ is nonnegative, and the whole difference increases to $\log(y/x)$. Therefore
\[
H^{(k)}(0)
=\lim_{B\to\infty}\int_0^\infty F(t)\left(\frac{l_B(S(t))-l_B(S'(t))}{24}\right)^k\,dt .
\]
The absolute integrand is bounded by $|F(t)|\,|\log t|^k$, which is integrable by the cusp estimates at both ends. At each $B$ the expression is a finite rational linear combination of $M_{m,n}$ with $m+n\le kB$. All forms are at level $N$. On 234446.a1 the case $k=2$ and the previously certified analytic upper bound reduce weak BSD for the curve to the vanishing of this limit.

For fixed $N,k\ge1$ the error is
\[
O_{N,k}\!\left((1+\log\log B)^k B^{-1/(2(N+1))}\right).
\]
To see this, put $\alpha=2\pi/\sqrt N$ and $\beta=(N+1)\alpha$. For $t\ge1$, the product for $\Delta$ gives $S(t)\ge e^{-48/\alpha^2}e^{-\beta t}$. Indeed
$-\sum_{j\ge1}\log(1-e^{-v j})\le e^{-v}/(1-e^{-v})^2\le v^{-2}$, and the two values of $v$ are $\alpha t$ and $N\alpha t$. On $1\le t\le R_B=(\log B)/(2\beta)$ both $S$ and $S'$ are at least $c B^{-1/2}$ with $c=e^{-48/\alpha^2}$. The omitted terms of $l_B(x)$ are bounded by $(1-x)^{B+1}/((B+1)x)$, so the logarithmic approximation there has error $O_N(e^{-c\sqrt B}/\sqrt B)$. The error for the $k$th power gains at most a factor $k(1+\log R_B)^{k-1}$. On $t\ge R_B$ the Mellin tail is $O_{N,k}((1+\log R_B)^k e^{-\alpha R_B})$ by the leading Fourier decay. Reflection gives the same bounds at the other cusp. This controls the real limit while retaining rational coefficients in every finite period combination.

## Reconstruction using a modular unit

For $N>1$ the weight-two form
\[
D_N(\tau)=\frac{N E_2(N\tau)-E_2(\tau)}{N-1}
=\frac{1}{2\pi i(N-1)}
  \frac{d}{d\tau}\log\frac{\Delta(N\tau)}{\Delta(\tau)}
\]
is the logarithmic derivative of a modular unit. It is holomorphic on the upper half-plane and at all cusps as a weight-two form. At a cusp the unit has a Laurent expansion $q_c^h$ times a holomorphic unit in the local parameter $q_c$, so its logarithmic derivative in the cusp coordinate has finite limit. The coefficient of $q^d$ for $d\ge1$ is
\[
\frac{24}{N-1}\left(\sigma_1(d)-{\boldsymbol 1}_{N\mid d} N\sigma_1(d/N)\right)>0.
\]
For $d=Nn$, the divisors $N e$ for $e\mid n$ all divide $d$, are distinct, and omit the divisor 1. For $N\nmid d$, the positivity follows from the divisor 1. Thus $R(t)=D_N(it/\sqrt N)$ satisfies $R(t)\ge1$ and is bounded by $R(1)$ on $t\ge1$. Under Fricke the unit $\Delta(N\tau)/\Delta(\tau)$ becomes $N^{-12}$ times its reciprocal, so the chain rule gives $R(1/t)=t^2 R(t)$. [Transformation of the discriminant via Dedekind eta](https://dlmf.nist.gov/23.18) · [Lean divisor-sum inequality](../MellinModularPullback.lean)

Set $x(t)=\sqrt{R(t)}$ and $y(t)=t\,x(t)$. Then both coordinates are at least one. One is at most $\sqrt{R(1)}$ and the other is at most $\sqrt{R(1)}\max(t,t^{-1})$. The table
\[
V_{m,n}=\int_0^\infty F(t)x(t)^{2m}y(t)^{2n}\,dt
=\Lambda_{fD_N^{m+n}}(1+2n)
\]
again consists of critical modular-symbol periods of cusp forms at the original level. Now the weight increment is two.

There is a reconstruction with a uniform truncated-integral error using this second table. Put
\[
U(v,w)=\int_0^\infty F(t)\cos(vx(t))\cos(wy(t))\,dt.
\]
For some $\delta>0$ the integral is holomorphic for $|\operatorname{Im}v|,|\operatorname{Im}w|<\delta$, using the bounds on $x,y$ and exponential cusp decay of $F$ as either $t$ or $1/t$ tends to infinity. Its Taylor coefficient of $v^{2m}w^{2n}$ is $(-1)^{m+n}V_{m,n}/((2m)!(2n)!)$. Thus the table determines $U$ on this connected region by continuation, including for all real $v,w$.

For real $a,b\ge1$, let
\[
C_T(a,b)=\int_0^T\frac{\cos(va)-\cos(vb)}{v}\,dv.
\]
Substituting $va$ and $vb$ in the two integrals, with a common lower cutoff tending to zero, gives
\[
C_T(a,b)=\log(b/a)-\int_{Ta}^{Tb}\frac{\cos u}{u}\,du,\qquad
|C_T(a,b)-\log(b/a)|\le4/T.
\]
The bound follows by integration by parts on the tails from $Ta$ and $Tb$ to infinity. In particular $C_T(x(t),y(t))$ is uniformly within $4/T$ of $\log t$. Hence
\[
\left|\int_0^\infty F(t) C_T(x(t),y(t))^2\,dt-H''(0)\right|
\le \frac8T\int_0^\infty |F(t)\log t|\,dt+
     \frac{16}{T^2}\int_0^\infty |F(t)|\,dt .
\]
All integrals are absolutely convergent. With $A=\lceil\sqrt N\rceil$, the Fourier bound $|F(t)|\le32A^2e^{-\alpha t/4}$ for $t\ge1$, $\alpha=2\pi/\sqrt N>1/A$, and reflection bound the right side by $8192A^4/T+4096A^3/T^2$.

The integral being approximated can be evaluated as a double integral on $[0,T]^2$ using only $U$. The numerator at $(v,w)$ before division by $vw$ is
\[
\tfrac12\bigl(U(v+w,0)+U(v-w,0)+U(0,v+w)+U(0,v-w)\bigr)
-U(v,w)-U(w,v).
\]
This follows from the cosine product formula. At an axis the cancelled difference is $O(v^2)$ or $O(w^2)$ since the second moments of $x,y$ against $|F(t)|\,dt$ are finite. This also justifies changing the order of the integrations. The identity supplies an exact reduction of the derivative to critical periods of cusp forms constructed from the logarithmic derivative of a modular unit.

The corresponding arithmetic step would need to control these critical periods as the weights vary. Although the forms have rational Fourier coefficients, they are products and can involve several Hecke eigenspaces. The normalized symbols of the individual eigenspaces use their own periods. A weight-varying congruence for Fourier coefficients by itself supplies no relation between the real periods in the limit above.

## Arbitrarily deep 13-adic coefficient congruences with nonzero complex periods

For $N=234446$ let
\[
W(\tau)=\frac{E_{12}(\tau)+N^6 E_{12}(N\tau)}{1+N^6},
\qquad E_{12}(q)=1+\frac{65520}{691}\sum_{d\ge1}\sigma_{11}(d)q^d .
\]
The coefficients of $W$ are 13-integral. Indeed, $N\equiv4\pmod{13}$, $1+N^6\equiv2\pmod{13}$, and $691\equiv2\pmod{13}$. Also $65520=13\cdot5040$, so $W(q)\equiv1\pmod{13}$. For every $n\ge0$ the rational cusp form
\[
f_n(\tau)=f(\tau)W(\tau)^{13^n}\in S_{2+12\cdot13^n}(\Gamma_0(N))
\]
has $q$-expansion congruent to that of $f$ modulo $13^{n+1}$ in $\mathbb Z_{13}[[q]]$. The elementary lift is that $(1+d)^p-1-pd$ is divisible by $d^2$ over any commutative ring. Thus if $d$ is divisible by $13^h$ with $h\ge1$, then $(1+d)^{13}-1$ is divisible by $13^{h+1}$. [Bernoulli normalization of Eisenstein coefficients](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean) · [Lean proof of the lifting congruence](../MellinModularPullback.lean)

Nevertheless the exact central value $\Lambda_{f_n}(1+6\cdot13^n)$ is positive for all sufficiently large $n$, while $\Lambda_f(1)=0$ for 234446.a1. Write $W_t=W(it/\sqrt N)$. It is at least one on the positive axis and $W_{1/t}=t^{12}W_t$ by the level-one transformation and the chosen combination of dilations. Since the root sign of $f$ is positive, the completed central value at exponent $j$ is
\[
2\int_1^\infty F(t)(t^6 W_t)^j\,dt .
\]
There is a $b>1$ for which $F(t)>0$ on $[b,\infty)$, from $a_1=1$ and the Fourier tail. Let $L=\max_{[1,b]}t^6 W_t\ge1$ and choose $T>b$ with $T^6>L$. The absolute contribution from the possible negative part is at most $2L^j\int_1^b |F(t)|\,dt$. The contribution from $[T,T+1]$ alone is at least $2T^{6j}\int_T^{T+1}F(t)\,dt$, which eventually dominates. Taking $j=13^n$ proves the complex positivity. The weight and the center tend to 2 and 1 in $\mathbb Z_{13}$ along this sequence, and all the coefficient congruences are at the original tame level. This example leaves open congruences for the separately normalized modular symbols of actual eigensystems.

## A projective-line test on the period-polynomial lattice

Let $p$ be prime, put $k=$ weight minus two, and suppose $k>0$ is divisible by $p-1$. Homogeneous polynomials of degree $k$ in $X,Y$ with coefficients in $\mathbb F_p$ can be evaluated on $\mathbb P^1(\mathbb F_p)$ since multiplying a representative by a unit leaves the value unchanged. Evaluation is equivariant for the action by substitution of $\mathrm{GL}_2(\mathbb F_p)$. The sum over the projective line is thus an equivariant map to the trivial module, a candidate for comparing polynomial-valued symbols with weight-two scalar symbols. A period polynomial obtained by integrating $(A X+B Y)^k$ has ordinary critical moments multiplied by their binomial coefficients. The tests below apply to this convention when those moments have been put in the coefficient lattice before reduction.

For the representatives $(x,1)$ and $(1,0)$ the trace of a pure power over any $\mathbb F_p$-algebra is
\[
T_k(A,B)=A^k+\sum_{x\in\mathbb F_p}(xA+B)^k.
\]
For $k=(p-1)p^n$ this is identically zero as a polynomial in $A,B$. At $n=0$ expand binomially and use $\sum_x x^j=0$ for $0\le j<p-1$ and $\sum_x x^{p-1}=-1$. The remaining term cancels $A^{p-1}$. For all $n$ apply Frobenius to the identity at $n=0$. Lean verifies the identity with an arbitrary coefficient ring of characteristic $p$. In particular the trace annihilates the binomially weighted periods at $k=12\cdot13^n$ even before any arithmetic comparison. [Lean projective trace identity](../MellinModularPullback.lean)

There is a stronger obstruction for those weights at the level of the coefficient representations. The span of the binomial-supported monomials is the image of the degree-$p-1$ binary polynomials under $X\mapsto X^{p^n}$ and $Y\mapsto Y^{p^n}$. Indeed $\binom{p-1}{j}$ is a unit modulo $p$ for every $0\le j\le p-1$. Evaluation of this subspace on the projective line is injective, since over $\mathbb F_p$ it reduces to a polynomial of degree at most $p-1$ on the $p$ finite points. Its image is the sum-zero subspace of the permutation representation, by the trace identity and dimension $p$. The constants split off since $p+1$ is a unit. A functional invariant under a transitive group of projective transformations has constant coefficients on the permutation basis. Extending an invariant functional on the sum-zero subspace by zero on constants therefore proves it is zero. This applies also to the transitive action of $\mathrm{SL}_2(\mathbb F_p)$, which is the reduction of $\Gamma_0(N)$ for $p\nmid N$. Thus this particular subspace of binomially supported periods has no equivariant scalar projection modulo $p$. The conclusion concerns the specified coefficient lattice and reduction. A divided-power lattice or an additional normalization step changes the problem.

Weights divisible by $(p-1)p^n$ can be chosen so the trace keeps the central coefficient. In general the binomial expansion gives
\[
T_k(A,B)=-\!\!\sum_{\substack{0<j<k\\p-1\mid j}}
\binom{k}{j} A^jB^{k-j}.
\]
By Lucas's theorem a term survives precisely when each base-$p$ digit of $j$ is bounded by the corresponding digit of $k$. A proper surviving $j$ with $p-1\mid j$ exists precisely when the digit sum of $k$ is at least $2(p-1)$. Necessity follows since both $j$ and the complementary digits $k-j$ have positive digit sum divisible by $p-1$. For sufficiency select $p-1$ digits counted with multiplicity within the available $k$ digits. For example, $k=(p^2-1)p^n$ gives the exact polynomial
\[
T_k(A,B)=-(A^p B-AB^p)^{(p-1)p^n}.
\]
At $n=0$, the coefficient $\binom{p^2-1}{j}$ reduces to one for each $j$ divisible by $p-1$, by the two digits $p-1,p-1$. Summing the resulting geometric polynomial gives the displayed determinant power. Frobenius proves the remaining cases.

For $p=13$ one can use $fW^{14\cdot13^n}$ in place of $fW^{13^n}$. The weight, central argument, and coefficient congruence still approach the weight-two data $13$-adically. Now $k=168\cdot13^n$ and the coefficient of $A^{84\cdot13^n}B^{84\cdot13^n}$ in $T_k$ is $-1$. Lean verifies this coefficient by Lucas's theorem. The trace at this weight includes 13 critical moments, with exponents $12j\cdot13^n$ for $j=1,\ldots,13$. So the central moment survives but remains mixed with the others. A congruence on the resulting sums would need a comparison of the normalized symbol lattices and their arithmetic data. [Lean central coefficient](../MellinModularPullback.lean)

### Ordinary symbols and a central-moment congruence

Work at level divisible by $p$ with the integral polynomial action $P|\gamma(X,Y)=P(dX-cY,-bX+aY)$ for $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. On symbols the action sends a divisor $D$ to $\gamma D$ before applying this polynomial substitution to its value. The representatives for $U_p^s$ are $\gamma_a=\left(\begin{smallmatrix}1&a\\0&p^s\end{smallmatrix}\right)$ with $a\bmod p^s$, by multiplying the ordinary base-$p$ representatives. In particular the substitution on each term is $P(p^sX,Y-aX)$. [Pollack–Stevens, §§2.1, 3.4 and 6.3](https://math.bu.edu/people/rpollack/Papers/Overconvergent_modular_symbols_and_padic_Lfunctions.pdf)

First, projective averaging gives zero on the ordinary part, even at the alternative weights above. Write $q=p^s$ and suppose $\varphi(q)=p^{s-1}(p-1)$ divides $k$, with $k\ge s$. Over $\mathbb Z/q$ the projective line consists of the representatives $(x,1)$ with $x\bmod q$ and $(1,py)$ with $y\bmod(q/p)$. The rank-one substitution of a summand of $U_p^s$ gives $P(0,1)$ if $Y-aX$ is a unit and zero otherwise. If $p\mid a$, exactly the $q$ points in the first chart give a unit. If $a$ is a unit, the charts contribute $q-q/p$ and $q/p$ units, respectively. In both cases the sum modulo $q$ is zero. Thus any integral symbol on which $U_p$ acts by a unit eigenvalue has zero projective trace modulo $q$. Lean verifies the rank-one calculation modulo $p$ in general. [Lean rank-one trace](../MellinModularPullback.lean)

There is a different congruence from using the same substitution before taking a scalar trace. Let $\Phi$ be a polynomial-valued eigensymbol whose coefficients are integral at $p$, with $U_p$ eigenvalue $\alpha$ a unit, and put $D=\{\infty\}-\{0\}$. In reduction modulo $q$ there is an identity of binary polynomials
\[
\alpha^s\Phi(D)(X,Y)
=\sum_{a\bmod q}\Phi(\gamma_aD)(0,1)(Y-aX)^k.
\]
This follows directly from homogeneity and $p^sX=0$ in the coefficient ring, with $X,Y$ kept as formal variables. For $0<j<k$, suppose $\varphi(q)\mid j$, $j\ge s$, $j$ is even and $\binom{k}{j}$ is a unit. Let $I_j(D)$ be the coefficient of $X^jY^{k-j}$ divided by $\binom{k}{j}$, and let $I_0(D)=\Phi(D)(0,1)$. Comparison of coefficients gives
\[
I_j(D)\equiv\alpha^{-s}\sum_{\substack{a\bmod q\\p\nmid a}}
\Phi(\gamma_aD)(0,1)
\equiv (1-\alpha^{-1})I_0(D)\pmod q.
\]
For the first equivalence use $(-a)^j=1$ on units and $0$ off units. For the second use the coefficient of $Y^k$ in the same identity, giving $\alpha^s I_0(D)$ for the sum over all $a$. The part with $p\mid a$ is $\alpha^{s-1}I_0(D)$ by $U_p^{s-1}$ at the endpoint, since the cusp $a/p^s$ reduces to $(a/p)/p^{s-1}$. In particular for $p=13$, $k=168\cdot13^n$ and $j=k/2$, all the hypotheses hold for $1\le s\le n+1$. This gives a congruence for the normalized central moment itself, whereas the projective trace only sees their sum. [Lean coefficient extraction](../MellinModularPullback.lean)

For the actual weight-two curve 234446.a1 at $13$ the unit root is $7$ modulo $13$, so $1-\alpha^{-1}$ reduces to $-1$. The ordinary comparison in a higher-weight family with that same residual eigenvalue therefore has a unit factor. Any arithmetic bridge along this route needs compatibility of the normalized endpoint periods across weights, and an independent comparison of their $13$-adic divisibility with the real limit for $\Lambda_E''(1)$. [Ordinary packet for 234446.a1](ordinary-packet-234446.md)
