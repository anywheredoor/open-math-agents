# Additive reconstruction over all conductors and the Euler recurrence

For the genuine cusp form of 234446.a1, the additive Fourier limits of its rational modular symbols are independent of the full sequence of denominators tending to infinity. This applies even when the denominators contain bad reduction primes. Conversely, any family satisfying the finite norm relations whose additive Fourier limits are independent of denominator must satisfy the complete Euler recurrence. This gives a more concrete condition than agreement among pure auxiliary-prime towers.

## Uniform reconstruction for genuine symbols

Let $f$ be a normalized weight-two newform of squarefree level $N$, write $f(z)=\sum_{j\ge1}a_j e(jz)$, and let $\lambda(a/M)=2\pi\int_0^\infty f(a/M+iy)\,dy$. Put $D=\gcd(N,M)$ and $Q=N/D$. Then $\gcd(Q,M)=1$, and $Q$ is an exact divisor of $N$. Choose $A,c\in\mathbb Z$ with $Qa c-A M=1$. The matrix
$$
W=\begin{pmatrix} Qa&A\\ QM&Qc\end{pmatrix}
$$
has determinant $Q$ and lower-left entry divisible by $N$, so represents the Atkin–Lehner operator at $Q$. It maps $-c/M+iv$ to $a/M+i/(QM^2v)$. For the $Q$-Atkin–Lehner eigenvalue $\eta_Q\in\{1,-1\}$, its weight-two multiplier on this vertical line is $-\eta_Q QM^2v^2$, canceling the Jacobian of the height inversion. Hence the asymmetric split with heights $y_0=M^{-3/2}$, $y_1=M^{-1/2}/Q$ yields
$$
\lambda(a/M)=
\sum_{j\ge1}\frac{a_j}{j}\left(
e(aj/M)e^{-2\pi j y_0}
-\eta_Q e(-\overline{Qa}j/M)e^{-2\pi j y_1}
\right).
$$
Lean checks the squarefree Bézout data in the conductor file and the reciprocal Möbius identity in MazurTateMoment.lean. [Atkin–Lehner matrix convention](https://doi.org/10.1007/s40993-022-00383-0)

Let $D_M(r)$ be the normalized unit-residue average of $\lambda(a/M)e(-ra/M)$ for a nonzero integer $r$. Write $\beta=3/8$, so $|a_j/j|\ll j^{-\beta}$ by Hasse's bounds and the Euler recurrences. For the direct sum use
$$
c_M(k)=\sum_{d\mid(M,k)} d\,\mu(M/d).
$$
For $r>0$, the term $j=r$ is exactly $(a_r/r)e^{-2\pi r y_0}$ since $c_M(0)=\varphi(M)$. There is no positive diagonal for $r<0$. For each divisor $d>2|r|$, the remaining positive indices $j\equiv r\pmod d$ have $j=r+kd\ge kd/2$, $k\ge1$. Their sum in absolute value is $\ll d^{-1}y_0^{\beta-1}$ by the decreasing-function integral estimate. For $d\le2|r|$, bound the full sum by $\ll y_0^{\beta-1}$ and sum the divisor weights $d$, bounded by a constant times $1+r^2$. Thus the total direct off-diagonal part is bounded by $\ll (1+r^2)\tau(M)y_0^{\beta-1}/\varphi(M)$.

For the dual sum, the complete Kloosterman bound is $\tau(M)\sqrt{M\gcd(r,j,M)}\le \tau(M)\sqrt{M|r|}$. After summing the smoothed coefficients this gives $\ll \sqrt{|r|}\,\tau(M)\sqrt M\, y_1^{\beta-1}/\varphi(M)$. Use $\tau(M)/\varphi(M)\le\tau(M)^2/M\ll M^{-1+1/32}$. This leads to
$$
D_M(r)=\mathbf1_{r>0}\frac{a_r}{r}e^{-2\pi r M^{-3/2}}+
O\big((1+r^2)M^{-1/32}+\sqrt{|r|}M^{-5/32}\big).
$$
The countable smooth test summations are justified by this polynomial bound in $r$. In particular the unnormalized real symbol paired with $K_N$ from the earlier notes, divided by $\varphi(M)$, tends to $\Lambda''(1)$ over all denominators $M\to\infty$. This estimate uses the classical Kloosterman theorem, with a constant uniform in the exact divisor $Q$ because $Q\mid N$. [Kloosterman bound, Iwaniec and Kowalski, (11.16)](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf)

## Mixed denominators force the Euler relation

For a packet family satisfying the finite norm relations, write $B_M(r)$ for the normalized additive Fourier coefficient at positive frequency $r$. The same derivation applies to real even packets, with a fixed factor of 2 in $B_M$ if desired. Fix any prime $\ell$ and any positive integer $M$. Use the three denominators $\ell M,\ell^2M,\ell^3M$. Projection from $\ell^3 M$ to $\ell^2M$ is paired by evaluating frequency $\ell r$ upstairs and $r$ downstairs. All fibers have size $\ell$ because $\ell$ already divides the lower denominator. Transfer from $\ell M$ to $\ell^2M$, tested at frequency $r$, gives zero unless $\ell\mid r$, in which case it gives $\ell$ times the lower unnormalized Fourier coefficient at $r/\ell$. These are the usual additive root-of-unity sums on the full fiber. After normalizing by $\varphi$ the exact relation is
$$
\ell B_{\ell^3 M}(\ell r)=a_\ell B_{\ell^2 M}(r)-
\mathbf1_{\ell\nmid N}\mathbf1_{\ell\mid r} B_{\ell M}(r/\ell).
$$
If all three limits are the same $B$, passing to the limit gives the complete Euler recurrence, including the bad-prime recurrence. By induction on the smallest prime factor of $r$, it determines $B(r)=B(1)a_r/r$ for $r>0$. Lean checks transfer orthogonality, the limit step, and uniqueness. [Finite norm relations, Proposition 2.4](https://dominikbullach.github.io/MazurTate.pdf)

For the dyadic balanced relabeling in the preceding note, the first positive additive Fourier coefficient, normalized so the genuine limit is 1, has limits $33/4$, $15/4$, and $6$ along $p^n$, $2p^n$, and $2^e p^n$ for fixed $e\ge2$, with $p$ any odd good prime. The rational forward relabelings have bounded output frequencies 2 and 4, and the inverse ones have none. For the two bounded outputs the $2^e$-Ramanujan factor is respectively absent, $-1$, or zero according to $e=0$, $e=1$, or $e\ge2$. The constant coefficient of the multiplier contributes 6 in all three cases. Thus the first coefficient at mixed denominators detects the alteration even when a long initial Fourier segment agrees along every pure good-prime tower.

## Finite combinations of profinite translations

This restriction also has a global form. Take any finite combination of profinite-unit translations applied to the genuine packets. For each unit $u\in\widehat{\mathbb Z}^{\times}$ with $u\ne\pm1$, there is a finite set of primes whose components cannot all agree with the same rational number. One prime suffices if its component is irrational. Otherwise choose two different rational components, since a rational diagonal unit at every prime would have to be $\pm1$. Take a common finite set $S$ that works for every nontrivial unit in the combination, and use denominators $(\prod_{p\in S}p)^n$.

For a unit $u$ under consideration and each fixed $r>0$, evaluate the additive coefficient at $k=\pm r u_M$ modulo $M$. The direct Ramanujan filter requires $j\equiv k$ modulo $M/\operatorname{rad}M$. Its smallest positive admissible $j$ tends to infinity whenever the selected local components have no common rational value. Any bounded subsequence would give $j/r=\pm u$ at every selected prime. The subsequent positive indices contribute $O(M^{-1/16})$ because $M/\operatorname{rad}M$ is a fixed multiple of $M$. Meanwhile $\gcd(k,M)=\gcd(r,M)\le r$ gives the same dual estimate. Thus all these translations disappear from the additive limit on this mixed-denominator path, leaving only the combined coefficients at $u=1$ and $u=-1$ for even packets. For a family with a full denominator-independent smooth-test limit, that limit must therefore be the same scalar times the genuine one.

This proves the uniformity and Euler implications for the genuine setup and identifies why the earlier altered examples required a restricted choice of denominators. It leaves the arithmetic step of proving that the recovered $\Lambda''(1)$ is zero.

## Nonvanishing of auxiliary primitive twists

There is a consequence for trying to force a vanishing central packet along a growing family of conductors. Suppose $M$ is squarefull, meaning $p^2\mid M$ for every $p\mid M$. If a character modulo $M$ is imprimitive, it factors through $M/p$ for some $p\mid M$. All $p$ elements of each projection fiber are units and the character is constant on it, whereas the additive weight $e(-a/M)$ sums to zero on that fiber. Thus no imprimitive character contributes to this additive coefficient.

Let $S_M=\varphi(M)^{-1}\sum_{a\in(\mathbb Z/M)^\times}\operatorname{Re}\lambda(a/M)e(-a/M)$. Finite multiplicative Fourier inversion and the Birch–Stevens formula at a primitive even character give
$$
S_M=\frac{M}{\varphi(M)^2}\sum_{\substack{\chi\bmod M\\ \chi\ {\rm primitive,\ even}}}L(f\otimes\chi,1).
$$
The product of the two Gauss sums is $M$ for a primitive even character. Odd characters give zero because the real symbol is even. The all-denominator reconstruction gives $S_M=1/2+O(M^{-1/32})$. There are exactly $\varphi(M)^2/(2M)$ primitive even characters when $M$ is squarefull and $M/\operatorname{rad}M>2$: the primitive count follows by Möbius inversion, and the even and odd counts agree since every modulus appearing with nonzero Möbius weight has size greater than 2. Consequently the mean of the primitive even central values tends to 1 over squarefull $M$. Every sufficiently large squarefull conductor therefore supplies a nonzero primitive even central value, including each sufficiently high layer of a prime-power tower. This is an aggregate statement and leaves the orders of the exceptional primitive twists and the untwisted derivative open. [Birch–Stevens interpolation, Remark 2.3(c)](https://dominikbullach.github.io/MazurTate.pdf)
