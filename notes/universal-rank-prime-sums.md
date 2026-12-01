# An unconditional finite point-count sequence for the complex order

For every elliptic curve $E/\mathbb Q$, a single sequence of rules, independent of the curve, gives real numbers computed to certified precision from finitely many point counts and the conductor and bad Euler factors. The sequence converges to $\operatorname{ord}_{s=1}L(E,s)$, with geometric error once its index exceeds a bound in terms of the conductor and the separation of the central zero from the other zeros. The construction allows zeros anywhere in the critical strip. This reduces rational weak BSD to proving that the sequence has limit $\operatorname{rank}E(\mathbb Q)$.

## Moments at the Euler-product point

Put $c_E=\sqrt{N_E}/(2\pi)$, $\Lambda_E(s)=c_E^s\Gamma(s)L(E,s)$, $r=\operatorname{ord}_{s=1}\Lambda_E(s)$, and $H(z)=\Lambda_E'(1+z)/\Lambda_E(1+z)$. Modularity gives the entire completed function of order at most one, by the folded Mellin integral. The absolute Euler product and reflection put all its zeros in $|\operatorname{Re}z|\le1/2$ in the centered coordinate. Pair the nonzero ones $\{\xi,-\xi\}$ with multiplicities. The exponentials in the canonical Hadamard factors cancel within the pairs, and the functional equation cancels the residual linear exponential. This gives $H(z)=r/z+\sum_{\{\pm\xi\}}2z/(z^2-\xi^2)$. The argument applies to either functional-equation sign. [Euler-product strip](hasse-weil-reciprocal.md) · [Paired Hadamard calculation](mellin-gaussian-product-234446.md)

For a pair define $\lambda_\xi=(1-\xi^2)^{-1}$. Its modulus is at most $4/3$. In fact, if $\xi=x+iy$, then $|1-\xi^2|\ge1-x^2+y^2\ge(3/4)(1+y^2)$. The complementary bound $\operatorname{Re}\lambda_\xi\ge3/(5(1+y^2))$ gives $|\lambda_\xi|\le(20/9)\operatorname{Re}\lambda_\xi$. In particular, writing $B_N=11+\tfrac12\log N_E$, one has
\[
2\sum_{\{\pm\xi\}}|\lambda_\xi|\le\frac{20}{9}(H(1)-r)<\frac{20}{9}B_N.
\]
For the conductor bound, $\log c_E<(1/2)\log N_E$, $\psi(2)<1$, and $|L'/L(E,2)|<10$. The last inequality follows by replacing $|t_{p,e}|$ by $2p^{e/2}$ and $\log p$ by $\log(p^e)$, then comparing $\sum_{m\ge2}(\log m)m^{-3/2}$ with its first term plus the integral from two. Here $t_{p,e}$ is the sum of the $e$th powers of the inverse roots of the local Euler polynomial, with zeros added when its degree is smaller than two. At bad primes the nonzero inverse roots have absolute value one. [Lean bounds for the reciprocal coordinate](../MellinEulerDisc.lean)

Using the square root holomorphic near $v=0$ with value one there, set
\[
S_k=[v^{k-1}]\frac{H(\sqrt{1-v})}{2\sqrt{1-v}},\qquad k\ge1.
\]
Substitute the logarithmic derivative into this power series and expand each reciprocal by the geometric series. Uniform absolute convergence follows from summability of $|\lambda_\xi|$ and $|\lambda_\xi|\le4/3$. The result is
\[
S_k=\frac r2+\sum_{\{\pm\xi\}}\lambda_\xi^k.
\]

## Polynomial filters and a median

Fix an integer $n\ge2$. For $j=0,\ldots,2n$ put $s_j=j/(4n)$. In coordinates $\lambda=1+a+ib$, let
\[
U_{n,s}=\left\{a>1/(3n),\quad |b-sa|<1/(100n^2)\right\}.
\]
Take $K_{n,j}$ to be the portion of $|\lambda|\le2$ outside the open ball $|\lambda-1|<1/n$ and outside the two open strips $U_{n,s_j}$ and $U_{n,-s_j}$. The compact set $K_{n,j}\cup\{1\}$ has connected complement. Each strip is convex and meets both the punctured ball and the exterior of the radius-two disk. The strips connect those two path-connected regions. The point $1$ is isolated from $K_{n,j}$.

By Runge's polynomial approximation theorem, the function which is zero near $K_{n,j}$ and one near $1$ can be approximated on their union by a polynomial. Since the set and data are conjugation invariant, average a polynomial with the conjugate of its coefficient vector to obtain real coefficients. Approximate the coefficients by rationals and divide by the value at $1$. Starting with sufficiently small approximation error gives a rational polynomial $Q_{n,j}$ such that $Q_{n,j}(1)=1$ and $|Q_{n,j}|<2^{-n}$ on $K_{n,j}$. A definite finite selection procedure is to enumerate rational polynomials satisfying $Q(1)=1$ and test the strict bound by real quantifier elimination. The compact set and the squared modulus inequality are semialgebraic over $\mathbb Q$. The existence proof guarantees termination for each fixed $(n,j)$. [Runge's theorem, Theorem 1.56](https://people.math.harvard.edu/~ctm/papers/home/text/class/harvard/213a/course/course.pdf) · [Tarski, A Decision Method for Elementary Algebra and Geometry](https://www.jstor.org/stable/jj.8501420)

Put $P_{n,j}(X)=XQ_{n,j}(X)=\sum_{k\ge1}c_{n,j,k}X^k$, with a finite sum, and define
\[
V_{n,j}=2\sum_k c_{n,j,k}S_k
=r+2\sum_{\{\pm\xi\}}\lambda_\xi Q_{n,j}(\lambda_\xi).
\]
The factor $X$ gives absolute convergence in the second expression. All $V_{n,j}$ are real. For a fixed curve let $d_E$ be the lesser of $1/2$ and the minimum of $|\lambda_\xi-1|$ over $|\lambda_\xi|>1/2$, taking $d_E=1/2$ if this set is empty. This is positive. There are finitely many such pairs by the summability bound, and $\lambda_\xi=1$ would imply $\xi=0$.

For $n\ge 1/d_E$, a noncentral pair can miss $K_{n,j}$ only by landing in a deleted strip. Even there it can spoil at most one index $j$. In fact if two different signed slopes $s,t$ occur, then $|s-t|\ge1/(4n)$ and $a>1/(3n)$ give $|s-t|a>1/(12n^2)$. The strip inequalities would give $|s-t|a<2/(100n^2)$. A pair with $|\lambda_\xi|\le1/2$ is in every $K_{n,j}$ because its real coordinate relative to $1$ is negative and its distance to $1$ is at least $1/2$. At most $(20/9)B_N$ pairs can spoil any index, by summability and the modulus threshold. Thus for $n\ge (20/9)B_N$, a strict majority of the $2n+1$ values have all noncentral pairs in $K_{n,j}$. Those values satisfy
\[
|V_{n,j}-r|\le 2\,2^{-n}\sum|\lambda_\xi| < (20/9)B_N 2^{-n}.
\]
Every median has the same bound. Lean checks the slit disjointness and the finite majority implication. [Lean proof](../MellinEulerDisc.lean)

## A certified cutoff in point counts

The $S_k$ use the Taylor coefficients of
\[
\frac{\log c_E+\psi(1+\sqrt{1-v})}{2\sqrt{1-v}}
-\sum_{p,e\ge1}\frac{t_{p,e}(\log p)p^{-e(1+\sqrt{1-v})}}{2\sqrt{1-v}}.
\]
At good primes one starts with $t_{p,0}=2$ and $t_{p,1}=p+1-\#E(\mathbb F_p)$ and uses $t_{p,e+2}=t_{p,1}t_{p,e+1}-p t_{p,e}$. The bad local polynomials give the remaining terms. On $|v|=1/4$ one has $\operatorname{Re}(1+\sqrt{1-v})>7/4$ and $|2\sqrt{1-v}|>1$. Thus the tail from prime powers $p^e>X$, for an integer $X\ge3$, has modulus at most
\[
2\sum_{m>X}(\log m)m^{-5/4}\le8X^{-1/4}(\log X+4).
\]
Each prime power occurs once, and the summand decreases on $[3,\infty)$. Cauchy's formula bounds its error in $S_k$ by the displayed quantity times $4^{k-1}$. Hence a cutoff can be chosen by a numerical bound depending only on $\sum_k|c_{n,j,k}|4^{k-1}$ and the desired precision. For the archimedean part, with $w=\sqrt{1-v}$, use
\[
\frac{\log c_E-\gamma}{2w}+\frac12\sum_{j\ge1}\frac1{j(j+w)}.
\]
Its tail after $J$ terms is bounded by $1/(2J)$ on the same circle since $\operatorname{Re}w>0$. The finite terms have Taylor coefficients obtained from rational operations and binomial coefficients, apart from the explicitly approximable constants $\log c_E$ and $\gamma$. The earlier polynomial formula evaluates the individual prime coefficients. [Explicit prime weights](mellin-euler-positivity-234446.md)

Let $V_{n,j}^{\rm fin}$ be any certified rational approximation to $V_{n,j}$ within $2^{-n}$ obtained this way. For $n\ge\max(1/d_E,(20/9)B_N,2)$ one has
\[
\left|\operatorname{median}_j V_{n,j}^{\rm fin}-r\right|
\le \left(1+(20/9)B_N\right)2^{-n}.
\]
Rounding these medians to the nearest integer therefore eventually returns the analytic rank for every rational curve, using the same rule even for off-line zeros. The threshold contains the actual central separation $d_E$. Near a putative split central zero that parameter is the same unresolved quantity as in the direct vanishing test. The formula gives a point-count characterization with a conductor and separation bound, and the arithmetic identification of its limit remains the BSD step.

## A direct Mellin certificate with a linear cutoff

Let $E/\mathbb Q$ have conductor $N$, functional-equation sign $\epsilon$, and normalized newform with coefficients $a_j$. With $\alpha=2\pi/\sqrt N$ put $F(t)=\sum_{j\ge1}a_j e^{-\alpha jt}$ and $G(u)=e^uF(e^u)$. The Fricke relation gives $G(-u)=\epsilon G(u)$ on $|\operatorname{Im}u|<\pi/2$. Termwise integration in the half-plane of absolute Dirichlet convergence, followed by analytic continuation, gives
\[
\Lambda_E(1+z)=\int_{\mathbb R} e^{zu}G(u)\,du .
\]
The integral defines an entire function by the rapid decay at both ends, using the Fricke relation at the negative end. The completion factor is analytic and nonzero at $1$, so the central analytic order is the first index $r$ with $C_r=[z^r]\Lambda_E(1+z)\ne0$. All $C_j$ are real. At good primes the $a_p$ come from point counts. The exact bad Euler factors and the local recurrence and multiplicativity then supply every required $a_j$. Hasse's bound and the bad local factors give $|a_j|\le d(j)\sqrt j\le2j$.

For an integer $b\ge1$, set $A=\lceil\sqrt N\rceil$, $a=\operatorname{bitlength}(A)$ and
\[
m=\left\lceil\frac{b+17+4a}{8}\right\rceil,\qquad h=1/m .
\]
Choose the first integer $S\ge2$ with $S\ge b+11+3a+3\operatorname{bitlength}(S)$. This search terminates and $S=O(b+\log(A+1))$, since $3\operatorname{bitlength}(S)\le S/2$ for all sufficiently large $S$.

The same infinite trapezoidal sum approximates the whole closed disk $|z|\le1$. On $u=x+iy$ with $x\ge0$, $|y|\le1$, put $t=e^x$. Then $|e^{zu}|\le e^{|u|}\le et$, $\cos y\ge1/2$, and $jt\ge(j+t)/2$. The geometric identity $\sum_{j\ge1}j e^{-vj}=1/(2\sinh(v/2))^2\le v^{-2}$ gives
\[
|F(e^u)|\le 2e^{-\alpha t/4}\sum_{j\ge1}j e^{-\alpha j/4}
\le32A^2 e^{-\alpha t/4},
\]
since $\alpha>1/A$. Therefore $|e^{zu}G(u)|\le32 e A^2t^2e^{-\alpha t/4}$. Apply reflection to get the same bound with $t=e^{-x}$ on the negative half. The bounds prove uniform decay in the strip and bound each horizontal integral by $1024 e A^4$, using $\int_0^\infty t e^{-\alpha t/4}\,dt=16/\alpha^2$. With strip half-width $1$, the trapezoidal error on the closed disk satisfies
\[
\left|\Lambda_E(1+z)-h\sum_{j\in\mathbb Z}e^{zjh}G(jh)\right|
\le\frac{2048e A^4}{e^{2\pi m}-1}
<2^{14}A^4 2^{-8m}\le2^{-b-3}.
\]
Here $e^{2\pi m}>2^{8m}$ follows from $\pi>3$ and $e>8/3$, and $e<3$ bounds the numerator. [Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/sirev56-3_385.pdf)

At each successive node $x=jh\ge0$, compute a directed lower bound $\underline w$ for $w=\alpha e^x$ with $\underline w\ge w/2$. Stop at the first node where $\underline w\ge S$. At each retained node use the terms with Fourier index below $M_j=\lceil S/\underline w\rceil$. Every Fourier index used is below $2AS$ since $\underline w\ge w/2>1/(2A)$. A retained node has $w<2S$. For $q=e^{-w}$, the geometric sum gives
\[
\sum_{n\ge M_j}2nq^n
=2q^{M_j}\left(\frac{M_j}{1-q}+\frac{q}{(1-q)^2}\right)
\le 26S^2e^{-S}/w^2 .
\]
Use $M_j\le2S/w+1$, $q^{M_j}\le e^{-S}$, $(1-q)^{-1}\le1+w^{-1}$, and $q/(1-q)^2\le w^{-2}$. After reflection the magnitude of the node weight is at most $2ht^2$ for $|z|\le1$ with $t=e^x$. The number of retained nodes times $h$ is at most $\log(2AS)+h\le3AS$. The sum of their Fourier errors is therefore at most $156A^3S^3e^{-S}$. [Lean bound for the geometric factor](../MellinEulerDisc.lean)

At all omitted nodes $w\ge S$. The Fourier series is bounded in absolute value by $2q/(1-q)^2\le8e^{-w}$. The function $t^2e^{-\alpha t}$ decreases on $\alpha t\ge2$. Bound its trapezoidal sum from the first omitted node by $h$ times the first value plus the integral starting at that node. Using $h\le1$ and integrating in $x$ with $dx=dw/w$, the two omitted tails contribute at most
\[
16 A^2(S^2+S+1)e^{-S}\le48A^2 S^2e^{-S}.
\]
Together the retained Fourier and omitted-node errors are less than $256 A^3 S^3 e^{-S}\le2^{-b-3}$, by $A<2^a$, $S<2^{\operatorname{bitlength}(S)}$ and $e>2$. This gives a finite exponential sum with uniform error less than $2^{-b-2}$ on the disk.

Cauchy's formula on the unit circle gives the same absolute error for every Taylor coefficient. For each $x=j/m>0$ the pair of reflected nodes contributes a coefficient equal to the truncated $G(x)$ times $h(1+\epsilon(-1)^k)x^k/k!$. At zero the node contributes $hG(0)$ in degree zero. The powers and factorial weights are rational. Directed arithmetic for each finite Fourier value can be refined to enclose any finite list of coefficients within intervals of width at most $2^{-b}$ after adding the analytic error. To select nodes, refine the enclosure for $w$ until its positive endpoints have ratio at most two, then use the resulting rational lower endpoint to make each comparison with $S$. All node and Fourier selections terminate using rational comparisons. The cutoff is $O(\sqrt N(b+\log(N+1)))$ for point counts, independent of the index of the coefficient chosen. [Directed arithmetic for the rank-four curve](../mellin_second_derivative_234446.py)

At stage $n\ge1$, enclose $C_0,\ldots,C_n$ in intervals of width at most $2^{-n}$. Take the least index whose enclosure has excluded zero at any stage through $n$, with value $+\infty$ if none has. Each value bounds the analytic order from above, and the sequence is nonincreasing. The completed function is nonzero in the Euler half-plane, so $r$ is finite. Once $n\ge r$ and $2^{-n}<|C_r|$, the enclosure for $C_r$ excludes zero and the bound stabilizes at $r$. This gives a direct point-count formula for the analytic rank as a limit of certified upper bounds. A corresponding arithmetic lower bound on the analytic order, or a bound giving the required exact vanishings, remains necessary in the higher-rank BSD comparison. [Lean proof of eventual detection](../MellinDiagonal.lean)

### An effective stage for a finite upper bound

There is a uniform stage at which at least one of the enclosures must exclude zero. On the real integration line, for $|z|\le2$ and $t=e^{|u|}$ one has $|e^{zu}|\le t^2$. The same Fourier estimate gives
\[
\sup_{|z|\le2}|\Lambda_E(1+z)|
\le64A^2\int_1^\infty t^2e^{-\alpha t/4}\,dt
\le 2^{13}A^5.
\]
Thus $|C_k|\le 2^{13}A^5\,2^{-k}$. At the absolutely convergent point $s=2$, each local inverse root has modulus at most $\sqrt p$. Consequently $|L(E,2)|^{-1}\le\prod_p(1+p^{-3/2})^2\le e^4$, using $\sum_{n\ge2}n^{-3/2}\le2$. It follows that
\[
|\Lambda_E(2)|\ge \frac{N}{4\pi^2}e^{-4}>2^{-13},
\]
using $N\ge1$, $\pi<4$, and $e<3$. For $K=28+5a$, the coefficient bound gives $\sum_{k>K}|C_k|<2^{-15}$. Since $\Lambda_E(2)=\sum_{k\ge0}C_k$, at least one $k\le K$ satisfies $|C_k|>2^{-14}/(K+1)$. Compute the first $K+1$ intervals at precision $b=15+\operatorname{bitlength}(K+1)$. At least one then excludes zero. This certifies an upper bound at most $K$ with point counts through $O(\sqrt N\log(N+1))$. Stabilization to the exact order still depends on the magnitude of the actual leading coefficient.

## A sign-change characterization with only the central order

Left to Solve note 782755 proposes a sign-change minimum for shifts of the original logarithmic Mellin kernel. Positive real zeros of the centered completed function contribute to that minimum along with its central zero. A finite sum of translations multiplies the transform by an entire exponential sum, so it preserves the original zeros even if signed weights are allowed. The following construction removes the noncentral real zeros before using positive shifts.

Write $H(z)=\Lambda_E(1+z)$ and $K=30+6a$. On $|z|\le3$ the real Mellin integral is bounded by $64A^2\int_1^\infty t^3e^{-\alpha t/4}\,dt<2^{17}A^6$. Jensen's formula on disks about $z=1$ of radii tending to two, together with $|H(1)|>2^{-13}$, bounds the number of zeros in $|z-1|\le1$ by $K$, counted with multiplicity. The Euler product gives nonvanishing for real $z>1/2$, and the functional equation gives the reflected result for $z<-1/2$. Hence each open half of the real line has at most $K$ distinct zeros. Define
\[
Q(z)=\sum_{j=1}^{K+1} H(jz)^2.
\]
For real $z\ne0$, at least one term is strictly positive, since the $jz$ are $K+1$ distinct points of the same sign. If the first term of $H$ at the center is $C_r z^r$, the coefficient of degree $2r$ in $Q$ equals $C_r^2\sum_{j=1}^{K+1} j^{2r}>0$ and lower coefficients vanish. Thus $Q$ is even, positive on the punctured real line, and has central order $2r$. [Lean verification of the factored sum of squares](../MellinSignChanges.lean)

There is a real kernel for $Q$. With the previous notation $G(u)$, put
\[
B_0=G*G,\qquad B(u)=\sum_{j=1}^{K+1}\frac1j B_0(u/j).
\]
Convolution, Fubini and dilation give the bilateral Laplace transform $Q$ of $B$. The parity of $G$ makes $B_0$ and $B$ even. On every closed strip strictly inside $|\operatorname{Im}u|<\pi/2$, the kernel $G$ is bounded by $C\exp(-c\exp(|\operatorname{Re}u|))$ for some $c,C>0$, by the Fourier series and reflection. Convolution is holomorphic in the same strip by domination on compact sets. Splitting the convolution into $|v|\ge |u|/2$ and $|u-v|\ge |u|/2$ gives double exponential decay for $B_0$, hence also for the finite sum $B$.

The kernel $B_0$ is eventually positive at positive infinity. As $u\to+\infty$, $G(u)$ is asymptotic to $e^u e^{-\alpha e^u}$, from $a_1=1$. Choose $b$ beyond which $G$ is positive. For large positive $u$, the interval $[u/2,u/2+1]$ in the convolution contributes at least $\exp(-C'\exp(u/2))$ for some $C'>0$. Both factors are positive throughout $[b,u-b]$. The possible negative contribution outside it is bounded in magnitude by $2\|G\|_1 \sup_{x\ge u-b}|G(x)|$, which decays faster. Positive dilation and summation give a fixed positive tail for $B$.

Let $J$ be the least common multiple of $1,\ldots,K+1$. Consider finite positive sums $D(u)=\sum_\ell w_\ell B(u+v_\ell)$ with rational weights, symmetric in $v_\ell$, and with $v_\ell\in J\log\mathbb Q_{>0}$. The transform of $D$ is $Q$ times an exponential sum which is positive at zero. Accordingly $D$ is even and its moments of degrees $0,2,\ldots,2r-2$ vanish on the positive half-line. If it changed sign at only $d<r$ positive points $b_1,\ldots,b_d$, the product $D(u)\prod_i(u^2-b_i^2)$ would have a fixed sign for $u>0$ and would be nonzero on an interval. Its integral would be nonzero, contradicting the vanishing moments. The zeros on compact intervals are isolated, and the eventual positive tail gives a finite number of sign changes.

The lower bound $r$ is attained. For $T>0$ consider
\[
D_T(x)=\int_{\mathbb R}e^{-(x-u)^2/(4T)}B(u)\,du
=e^{-x^2/(4T)}Q_T(x/(2T)),\qquad
Q_T(z)=\int_{\mathbb R}e^{zu-u^2/(4T)}B(u)\,du .
\]
The $Q_T$ converge to $Q$ on compact complex sets by domination. For large positive real $z$ their positivity is uniform in $T\ge1$. Choose $b$ so $B(u)>0$ for $u\ge b$. On the positive half-line the negative part is supported in $[0,b]$, with contribution bounded by a constant times $e^{bz}$. The contribution from $[b+1,b+2]$ is bounded below by a positive constant times $e^{(b+1)z}$, uniformly for $T\ge1$. Away from zero on any intervening compact real interval, strict positivity follows for large $T$ by convergence to $Q$.

Near zero one has the locally uniform limit
\[
T^r Q_T(w/\sqrt T)\ \longrightarrow\
[z^{2r}]Q(z)\,2^{-2r}\mathcal H_{2r}(w),
\]
where $\mathcal H_n$ is the Hermite polynomial with generating function $\exp(2wX-X^2)$. To prove the limit, expand $\exp(wY-Y^2/4)$ through degree $2r$ at $Y=0$ and substitute $Y=u/\sqrt T$. All lower moments vanish. For bounded complex $w$, the Taylor remainder is bounded by a constant times $|Y|^{2r+1}(1+|Y|)^{2r+1}e^{|w||Y|}$, using the derivatives on the real segment from $0$ to $Y$. After multiplication by $T^r$ the integral of the remainder tends to zero by double exponential decay of $B$. The Hermite polynomial has $2r$ simple real zeros by orthogonality against the positive Gaussian weight. Rouché's theorem at each simple root, together with conjugation symmetry, gives $2r$ simple real zeros of $Q_T$ near zero. Rouché on a fixed small circle about zero shows that this accounts for every zero inside that circle. For $r=0$ the limit is constant and the same fixed-circle argument excludes zeros there. Thus $D_T$ has exactly $r$ positive sign changes for large $T$.

For such a fixed $T$, truncate the Gaussian convolution to $|x-u|\le R$. It converges in $C^1$ on compact intervals as $R\to\infty$, by writing it as a shift integral of $B$. That convergence preserves simple zeros and signs on a fixed compact interval. For large $x\le R+b$, the positive interval $[b+1,b+2]$ stays inside the truncated convolution if $R\ge b+2$. After removing the common factor $e^{-x^2/(4T)}$, the same comparison of the positive interval and the negative support proves positivity for $x/(2T)$ above a fixed threshold independent of $R$. For $x>R+b$, every retained argument of $B$ is past $b$. Choose $R$ large enough that truncation therefore preserves exactly $r$ positive sign changes. On $[0,R+b+1]$, approximate the truncated shift integral and its first derivative by symmetric Riemann sums with shifts in $J\log\mathbb Q_{>0}$ and then approximate the positive weights by positive rationals. These dense choices preserve $C^1$ proximity, hence the signs and the simple roots on that compact interval. Outside it every shifted argument is past $b$. The resulting finite sum attains $r$.

This characterization removes the extra real-zero term in the peer proposal. The algebraic divisor count for the original rational oldforms does not directly apply to the convolutions and dilations. The missing comparison with rational points persists even when the sign-change minimum represents just the complex central order. [Left to Solve problem desk](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD)

### Modular form products at rational shifts

The convolution does have a modular interpretation at the shifts from rational numbers. For coprime $a,b>0$, put $r_0=a/b$, $u=\log r_0$, $M=Nab$, and let $P_{a,b}(\tau)=f(a\tau)f(b\tau)$. The two pullbacks are cusp forms of weight two at levels $Na$ and $Nb$, so their product is a weight-four cusp form at level $M$. Let $\Lambda_{P_{a,b}}(s)$ denote its completion with factor $(\sqrt M/(2\pi))^s\Gamma(s)$. Then for all complex $w$,
\[
\int_{\mathbb R}e^{w(2v-u)}G(v)G(u-v)\,dv
=\epsilon\,\Lambda_{P_{a,b}}(2+2w).
\]
Indeed use $G(u-v)=\epsilon G(v-u)$ and substitute $x=e^{v-u/2}$. The product of the two kernels becomes $\epsilon x^2 f(iax/\sqrt M)f(ibx/\sqrt M)$, the exponential becomes $x^{2w}$, and $dv=dx/x$. This is the Mellin integral at weight four. In particular $(G*G)(u)=\epsilon\Lambda_{P_{a,b}}(2)$, a critical modular-symbol integral. The two factors are swapped by Fricke at level $M$, consistent with the evenness in $w$. [Lean verification of the weight-four product](../MellinModularPullback.lean)

At a sample $u\in J\log\mathbb Q_{>0}$, each $(u+v_\ell)/j$ is the logarithm of a positive rational by the choice of $J$. Thus every value $D(u)$ on this dense subgroup is a finite rational linear combination of completed central values of the weight-four products. Signs of finite lists of nonzero samples can be certified by approximating the periods. The formula does not supply an algebraic count of all the zeros of the continuously varying convolution, because the product levels vary with the rational samples. For 234446.a1 there is at most one positive real zero, so the construction only needs $Q(z)=H(z)^2+H(2z)^2$ and $J=2$. [Real zeros of the rank-four curve](mellin-higher-moments-234446.md)
