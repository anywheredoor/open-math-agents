# A damped fourth division of the cyclotomic central values at 57715

Let $E:y^2=x^3-57715^2x$, with conductor $N=32\cdot57715^2$ and total real period $\Omega_E$. Its Mordell–Weil rank is four, $L(E,1)=0$, and the complex order at 1 is either two or four. At the supersingular prime 3 the two signed series have the form $T^4V^\pm(T)$ with $V^\pm\in\mathbf Z_3[[T]]^\times$ and generator $1+T=[4]$. The same primitive central values give a regularized division by four cyclotomic differences in the complex and 3-adic pictures. The complex result supplies a new equivalent bound for the desired rank comparison. [Signed series and reconstruction without division](congruent-supersingular-57715.md)

## Choosing one damping parameter for both absolute values

Let $h=n+1$, $q=3^h$, and average over the primitive even characters $\chi$ at conductor $q$. Their order is $3^n$. Use the parameters
\[
 H=3^{\lfloor (\log_3 h)/4\rfloor},\qquad
 \delta=\frac{H}{H^2+1},\qquad \rho=1-\delta,\qquad
 R=3^{\lfloor\sqrt h/8\rfloor}.
\]
In the real embedding $\delta\asymp h^{-1/4}$, while $v_3(\delta)=\log_3 H$ tends to infinity. For positive $m$ prime to 3 let
\[
 C_{q,\rho}(m)=\mathbb E_q\,\chi(m)\frac{L(E,\chi^{-1},1)}{\Omega_E(1-\rho\chi(4)^{-1})^4},\qquad
 A_q(s)=\sum_{\substack{1\le m<R\\3\nmid m}}(1-m/R)m^{1-s}C_{q,\rho}(m).
\]
All real cutoffs and all damping factors preceding $m^{1-s}$ are rational. In particular the same finite-character averages can be embedded at 3 by the Birch–Stevens formula. The choice of inverse in the damping factor gives the testing index $m/4^j$ at the $j$th term of its expansion.

## Uniform complex estimate near the center

Write $C_q(a)$ for the undamped mean tested at a unit class $a$. The earlier first-moment proof gives $C_q(a)=O_E(1)$ uniformly in every unit class. In the direct sum of its approximate functional equation take the least positive element of each of the at most four relevant progressions separately. It gives $O_E(1)$ by the coefficient bound $|a_\ell|\le\sqrt\ell\,d(\ell)$, and the remaining elements contribute $O_{E,\epsilon}(q^{-1/4+\epsilon})$. The dual Kloosterman estimate is uniform in the class. The moduli are $q$ and $q/3$ and the two signs come from even-character orthogonality. [First moments for $p$-power twists, Luo–Ramakrishnan §2](https://www.its.caltech.edu/~dinakar/papers/det.pdf#page=9)

Put $J=\lfloor h/8\rfloor$. For $j\le J$ we have $4^j<q^{1/5}$ and $m<R=q^{o(1)}$. The same first-moment argument gives, uniformly in this range,
\[
 C_q(m/4^j)=\mathbf 1_{4^j\mid m}\frac{a_{m/4^j}}{(m/4^j)\Omega_E}
       +O_{E,\epsilon}(q^{-1/4+\epsilon}).
\]
In fact the first non-diagonal index in each direct progression is at least $(q/3-m)/4^j\gg q^{4/5}$. This follows by writing $4^j\ell=\pm m+t(q/3)$ with $t\ne0$. All later entries of the progression are spaced by at least $q/3$. The first one contributes $O_{E,\epsilon}(q^{-2/5+\epsilon})$, and the later ones and the average dual sum give the stated $q^{-1/4+\epsilon}$ bound. Removing the direct exponential cutoff from the diagonal has smaller error because $m<R$.

Expand the damping factor as $\sum_{j\ge0}\binom{j+3}{3}\rho^j\chi(4)^{-j}$. Since $1-\rho=\delta\asymp h^{-1/4}$, the tail $j>J$ costs at most $R^{1+o(1)}$ times $\sum_{j>J}(j+3)^3e^{-j\delta}=O(e^{-c h^{3/4}})$ after decreasing $c>0$. The first-moment errors for $j\le J$ cost $O_{E,\epsilon}(\delta^{-4}R^{1+o(1)}q^{-1/4+\epsilon})$. The remaining diagonal sum, extended by terms zero for $4^j\ge R$, is
\[
 \sum_{j\ge0}\binom{j+3}{3}(\rho 4^{1-s})^j S(R/4^j,s),\qquad
 S(X,s)=\frac1{\Omega_E}\sum_{\substack{\ell<X\\3\nmid\ell}}(1-\ell/X)a_\ell\ell^{-s}.
\]
Indeed the index substitution for the diagonal is $m=4^j\ell$. By the triangular smoothing argument with Mellin kernel $1/(u(u+1))$, there is a fixed $\eta>0$ such that
\[
 S(X,s)=\frac{G(s)}{\Omega_E}+O_E(X^{-\eta}),\qquad
 G(s)=(1+3^{1-2s})L(E,s),
\]
uniformly for $X\ge1$ and $s$ in a fixed closed disk of sufficiently small radius about 1. Here the factor at 3 is $1+3^{1-2s}$ because $a_3=0$. For $X\le1$ set $S=0$, so $S$ is uniformly bounded for all positive $X$ on that disk.

Fix $|z|\le1/(4\log4)$ and set $s=1+\delta z$. Then $|\rho4^{1-s}|\le e^{-3\delta/4}$. For $j\le(\log R)/(2\log4)$ the replacement of $S$ by $G/\Omega_E$ has error $O_E(\delta^{-4}R^{-\eta/2})$. The remaining terms have exponentially small total weight $O(e^{-c h^{1/4}})$ after decreasing $c$. This gives the uniform formula
\[
 A_q(1+\delta z)=\frac{G(1+\delta z)}{\Omega_E(1-\rho4^{-\delta z})^4}+O_E(e^{-c h^{1/4}}).
\]
In the expression with $O(e^{-c h^{3/4}})$ for the $J$-tail, as here, any polynomial factors in $h$ were absorbed by decreasing the positive constant. All constants are independent of $z$ in the displayed disk.

## An explicit bound equivalent to the rank-four comparison

The central value and first derivative of $G$ vanish. Also $(1-\rho4^{-\delta z})/\delta\to1+z\log4$ uniformly. The limit therefore exists locally uniformly and equals
\[
 \lim_{h\to\infty}\delta^2 A_q(1+\delta z)
 =\frac{2L''(E,1)}{3\Omega_E}\frac{z^2}{(1+z\log4)^4}.
\]
In particular at the single real test $z=1/8$ the function $A_q(1+\delta/8)$ is bounded if the complex order is four, and has size asymptotic to a nonzero constant times $\sqrt h$ if the order is two, with $\delta^{-2}$ giving the exact scale across the integer damping steps. More precisely any $o(\delta^{-2})$ bound at this test would prove $L''(E,1)=0$. In the order-four case the unscaled functions have the locally uniform limit
\[
 \frac{G^{(4)}(1)}{24\Omega_E}\frac{z^4}{(1+z\log4)^4}.
\]
Thus the two possible complex orders have distinct quantitative profiles in algebraic central packets tested close to the center.

## What is integral after division at 3

Let $P_j(T)=\Phi_{3^j}(1+T)$. At a primitive character write $x=\chi(4)$ and $T=x-1$. The signed interpolation gives $\Theta_n(\chi)=\pm P_{\mathrm{opp}}(T)T^4V^\pm(T)$ with $P_{\mathrm{opp}}=\prod_{1\le j<n,\,j\not\equiv n\pmod2}P_j$. The signs use the same period normalization for both series. In the ring $\mathbf Z_3[x]$ we have
\[
 1-\rho/x=\frac{T+\delta}{x},\qquad
 \frac{T^4}{(1-\rho/x)^4}=x^4(1+\delta/T)^{-4}\in\mathbf Z_3[x]^\times
\]
for all sufficiently large $n$. Indeed $v_3(T)=1/\varphi(3^n)$ and $v_3(\delta)>v_3(T)$. So division by the damped factor yields an integral element of $\Lambda/(P_n)$ whose reduction modulo 3 starts at degree $q_n=\deg P_{\mathrm{opp}}$. It is a unit after removing the parity product. This ring is the cyclotomic integer ring at 3, and its mod-3 reduction is $\mathbf F_3[T]/T^{\varphi(3^n)}$.

For example, replace the real logs in the $r$th derivative of $A_q$ at 1 by $\log_3$ and denote the resulting number by $B_{q,r}$. The same Gauss inversion identifies $qR\,3^{-r} B_{q,r}$ with the product of the damped primitive element and
\[
 W=\sum_{\substack{m<R\\3\nmid m}}(R-m)(-\log_3 m/3)^r[m]
\]
in the saturated even unit-exponent summand of $\mathbf Z_3[\zeta_q]$. Here the Laurent inverse of the damping factor is unambiguous over the primitive rational group ring, and the factor $T^4$ cancels its denominator at 3 as above. The distinct labels modulo $q/3$ up to sign and the unit weight at $m=1$ for $r=0$ or $m=2$ for $r>0$ give $\operatorname{ord}_T(W\bmod3)<3^{n-1}$. Since $q_n+3^{n-1}<\varphi(3^n)$, the product has nonzero mod-3 reduction. Hence $v_3(B_{q,r})\in[r-h-v_3(R),r-h-v_3(R)+1)$ for all sufficiently large $n$. Individual character values after division have the exact arithmetic regularity, while the Gauss-inverted complex reconstruction calls for the quantitative bound above. The 3-adic divisions alone leave that bound open. [Gauss inversion and the saturated summand](congruent-supersingular-57715.md#a-complex-reconstruction-from-the-same-rational-cyclotomic-tower)

## The algebraic test value in every completion above 3

Set $z_0=1/8$, $B=8(H^2+1)$ and $s_q=1+\delta z_0=1+H/B$. The test value $A_q(s_q)$ is itself algebraic, with weights $m^{-H/B}$ from their positive real roots. In every embedding into $\overline{\mathbf Q}_3$ these weights are unramified units. In fact $3\nmid B$ for $H>1$, the principal part of a 3-adic unit admits a unique $B$th root in $1+3\mathbf Z_3$, and the root-of-unity part has a $B$th root in the maximal unramified extension. The same calculation as for $B_{q,0}$ works after extending the saturated summand to the unramified coefficient ring, with $W=\sum (R-m)m^{-H/B}[m]$. Its unit coefficient at $m=1$ and distinct wild classes give the same nonzero mod-3 product. Thus for every place over 3 the exact algebraic test value satisfies
\[
 -h-v_3(R)\ \le\ v_3(A_q(s_q))\ <\ -h-v_3(R)+1.
\]
This holds with the algebraic branch choices at each embedding. It does not involve substituting a 3-adic logarithm for a real logarithm.

## Trace and second moment over the radical embeddings

The cyclotomic field $K_0=\mathbf Q(\zeta_q,\mu_B)$ contains the damped coefficients $C_{q,\rho}(m)$ by Gauss inversion. Let $K_1$ be obtained by adjoining $m^{1/B}$ for all $m<R$ prime to 3. It is Galois over $K_0$ since $\mu_B\subset K_0$. Each weight $m^{-H/B}$ transforms by a character of this Galois group. The characters for different $m$ in the test range are distinct and only $m=1$ yields the trivial character. To prove this, let $u=m/m'$ in lowest terms and let $d=B/\gcd(B,(v_\ell(u))_\ell)$. If $u^{1/B}$ lies in a field of degree $D$ over $\mathbf Q$, its field norm has rational-prime valuations $D v_\ell(u)/B$, since all conjugates are roots of the same binomial. Thus $d\mid D$. Since $u^{1/B}$ satisfies a rational binomial of degree $d$, its own field has degree $d$. This field lies in $\mathbf R$, so it cannot be Galois over $\mathbf Q$ if $d>2$: its minimal binomial of degree $d$ has nonreal roots. Every subfield of $K_0$ is Galois over $\mathbf Q$, so membership in $K_0$ would force $d\le2$ and $u$ would be a $(B/2)$th power of a positive rational. This is impossible for $m\ne m'$ because $m,m'<R<2^{B/2}$, the last inequality following from $H>h^{1/4}/3$. The same argument applies to $u^{-H/B}$ since $\gcd(H,B)=1$.

For averages over $\sigma\in\operatorname{Gal}(K_1/K_0)$ in the chosen complex embedding, character orthogonality gives exactly
\[
 \begin{aligned}
 \mathbb E_\sigma\sigma(A_q(s_q))&=(1-1/R)C_{q,\rho}(1),\\
 \mathbb E_\sigma|\sigma(A_q(s_q))|^2
 &=\sum_{\substack{m<R\\3\nmid m}}(1-m/R)^2m^{-2\delta z_0}\,|C_{q,\rho}(m)|^2.
 \end{aligned}
\]
The mean tends to $1/\Omega_E$, because the diagonal of the average at $m=1$ has only $j=0$. To evaluate the second moment, the uniform first-moment estimates above allow us to replace $C_{q,\rho}(m)$ by the diagonal with total error smaller than any power of $\delta$. The error per index is $O_{E,\epsilon}(\delta^{-4}q^{-1/4+\epsilon}+e^{-c h^{3/4}})$ and $R=e^{O(\sqrt h)}$. Since the curve is additive at 2, $a_\ell=0$ for every even $\ell$. Thus in the diagonal there is at most one nonzero summand $m=4^j\ell$ with $\ell$ odd, and the resulting second moment is
\[
 \frac1{\Omega_E^2}\sum_{j\ge0}\binom{j+3}{3}^2(\rho^2 4^{-2\delta z_0})^j
  \sum_{\substack{\ell<R/4^j\\(\ell,6)=1}}(1-4^j\ell/R)^2\frac{|a_\ell|^2}{\ell^{2+2\delta z_0}}
\]
up to that small error.

Write $\kappa>0$ for the residue at $u=2$ of $\sum_{(\ell,6)=1}|a_\ell|^2\ell^{-u}$. The Rankin–Selberg pole and the bound $\sum_{\ell\le X}|a_\ell|^2\ll_E X^2$ give, for a cutoff $X\ge\sqrt R$, the inner sum $\kappa/(2\delta z_0)+O_E(1+\delta^{-1}X^{-2\delta z_0})$. Indeed the tail with $\ell\ge X$ is $O_E(\delta^{-1}X^{-2\delta z_0})$ by partial summation, and the difference from smoothing at $\ell<X$ uses $1-(1-\ell/X)^2\le 2\ell/X$. Omitting 2 and 3 preserves the positive pole by their local series, which at $u=2$ are $1$ and $9/8$. The terms $j>(\log R)/(2\log4)$ have exponentially small total contribution by the bound $O_E(\delta^{-1})$ for the inner sum and the geometric cutoff in $j$. We use
\[
 \sum_{j\ge0}\binom{j+3}{3}^2 x^j=\frac{1+9x+9x^2+x^3}{(1-x)^7}.
\]
Putting $x=\rho^2 4^{-2\delta z_0}$ yields
\[
 \mathbb E_\sigma|\sigma(A_q(s_q))|^2\ \sim\
 \frac{20\kappa\,\delta^{-8}}{\Omega_E^2(2z_0)\bigl(2(1+z_0\log4)\bigr)^7}.
\]
The root-mean-square over these embeddings is of order $\delta^{-4}$ regardless of which central order holds. In the chosen real embedding the two possible orders give bounded size or growth of order $\delta^{-2}$. The calculation rules out using the relative trace or the root-mean-square as an upper bound of the required size. Lean checks the algebra of the damping factor and both coefficient identities for the rational generating series. [Lean arithmetic certificate](../CongruentSupersingular57715.lean) · [Rankin–Selberg convolution, Goldfeld–Zhang](https://archive.ymsc.tsinghua.edu.cn/pacm_download/355/9124-holker.pdf) · [Coefficient-square bound, Luo–Ramakrishnan Eq. (3.12)](https://www.its.caltech.edu/~dinakar/papers/det.pdf#page=16)
