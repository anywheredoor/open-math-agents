# Finite Selmer ranks and the complex central order

The proposed comparison using finite Selmer dimension fails even in analytic rank zero. Replacing finite Selmer dimension by full $p$-power Selmer corank avoids that counterexample. The known low-corank approach still cannot be applied to the rank-four curve 234446.a1 by adding strict conditions at finitely many primes. The arithmetic calculations below show this at every finite 13-descent level for a set of four auxiliary primes that does kill the first level.

## An exact counterexample to the claimed global Selmer bound

Theorem 3.1 in Wei's August 2026 claimed global proof asserts $\dim_{\mathbb F_p}\operatorname{Sel}_p(E)\le\operatorname{ord}_{s=1}L(E,s)$ for every rational elliptic curve and every prime. Take $E_0:y^2=x^3-x$, of conductor 32, and $p=2$. [Claimed proof, Theorem 3.1](https://zenodo.org/records/21805676/files/BSD_Global_Proof_WeiChangmin.pdf) · [Curve 32.a3](https://www.lmfdb.org/EllipticCurve/Q/32/a/3)

The normalized weight-two newform is $f(z)=\eta(4z)^2\eta(8z)^2$. On the positive imaginary axis its Euler product is strictly positive and $f(it)\le e^{-2\pi t}$. The Fricke identity follows directly from the eta transformation, giving $f(i/(32t))=32t^2f(it)$. Thus at the center the Mellin identity gives
$$
0<L(E_0,1)=4\pi\int_{1/\sqrt{32}}^\infty f(it)\,dt
\le 2e^{-2\pi/\sqrt{32}}<1.
$$
This proves analytic rank zero and also contradicts Theorem 2.1 as stated for $r=0$, when its constant and empty height determinant would give $L(E_0,1)=1$. [Martin–Ono, level 32 newform](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf)

The Kummer class of $P=(0,0)$ belongs to $\operatorname{Sel}_2(E_0)$ and is nonzero. Indeed, a rational point $Q$ with $2Q=P$ would have coordinates $(x,y)$ with $y\ne0$. The duplication equation would give $(3x^2-1)^2=8x(x^3-x)$, which reduces to $(x^2+1)^2=0$. Thus $\operatorname{Sel}_2(E_0)\ne0$, contradicting Theorem 3.1 independently of any rank computation. Lean checks this arithmetic and the nontrivial quotient class under any injective Kummer map. [Lean certificate](../SelmerRankObstruction.lean)

The preprint's attached Lean file leaves its higher Gross–Zagier and finite-Selmer inequalities as `sorry`. The invocation of the rank lower bound uses reflexivity to supply a premise equating analytic and algebraic ranks. [Attached Lean source](https://zenodo.org/records/21805676/files/BSD_Formalization.lean)

## An exact supersingular counterexample to the sum of signed orders

The proof of Theorem 4.2 in Gnayoro's July 2026 claimed BSD proof says that the sum of the orders of Pollack's signed functions $L_p^+$ and $L_p^-$ equals the complex central order by interpolation. Take $E:y^2+y=x^3-x$ of conductor 37 and $p=17$. Its complex analytic rank is one. Its discriminant is 37 and the point count over $\mathbb F_{17}$ is 18, so the reduction is good and $a_{17}=0$. This gives a counterexample at an odd supersingular prime with exactly the hypothesis of Pollack's decomposition. [Claimed proof, Theorem 4.2](https://zenodo.org/records/21310106) · [Gross's calculation of analytic rank one](https://abel.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=21)

Let $\pm\alpha$ be the roots of $X^2+17$. At the trivial character, Proposition 2.11 in Pollack gives zero for both unbounded functions $L_{17,\alpha}$ and $L_{17,-\alpha}$ because $L(E,1)=0$. But by Theorem 5.1 their values at zero are
\[
c_+L_{17}^+(0)+\alpha c_-L_{17}^-(0),\qquad
c_+L_{17}^+(0)-\alpha c_-L_{17}^-(0),
\]
where $c_\pm=\log_{17}^\pm(0)\ne0$ by the products defining the logarithms. Adding and subtracting show that both signed values vanish. Thus $\operatorname{ord}_0 L_{17}^++\operatorname{ord}_0 L_{17}^-\ge2$, whereas the complex order is 1. Lean checks the finite-field count and the power-series order inequality. [Pollack, Proposition 2.11 and Theorem 5.1](https://math.bu.edu/people/rpollack/Papers/On_the_padic_Lfunction_of_a_modular_form_at_a_ss_prime.pdf) · [Lean certificate](../SelmerRankObstruction.lean)

More generally this local change of coordinates preserves the minimum of the two orders. The logarithms are units at zero and the matrix of the two decompositions is invertible over the coefficient field. Divisibility of both entries by $T^j$ is therefore equivalent on the two sides for every $j$. When $a_p=0$ and the rational signed functions have equal finite order, their leading coefficients cannot cancel in either unbounded function, because $\alpha$ has $p$-adic valuation $1/2$ and is outside $\mathbb Q_p$. This local relation has no complex-order conclusion.

There is also a separate issue with the control step of Theorem 4.2. A torsion Iwasawa module has rank zero over $\Lambda=\mathbb Z_p[[T]]$, and its specialization can still have positive $\mathbb Z_p$-rank. For example $X=\Lambda/(T^d)$ with $d>1$ has specialization $X/TX=\mathbb Z_p$ and its characteristic power series has order $d$. Rank over $\Lambda$, rank after specialization, and characteristic-power-series order therefore require different arguments.

## Exact effect of four auxiliary primes on 234446.a1

For $E=[1,-1,0,-79,289]$ put $A=E(\mathbb Q)$. The rank is four, the torsion is trivial, and $\Sha(E/\mathbb Q)[13^\infty]=0$ by the [ordinary packet calculation](ordinary-packet-234446.md). Hence $\operatorname{Sel}_{13^n}(E/\mathbb Q)$ identifies with $A/13^nA$ by Kummer at every $n\ge1$.

The local computation uses the four points $(4,3),(5,-2),(6,-1),(8,7)$. At each good auxiliary prime $\ell$, multiplication by $\#E(\mathbb F_\ell)/13$ projects onto the subgroup of order 13 up to a unit. Select the first nonzero projected point as the generator and express all four projections in this generator:
$$
\begin{array}{c|r|rrrr}
\ell&\#E(\mathbb F_\ell)&P_1&P_2&P_3&P_4\\\hline
443&455&1&0&5&3\\
677&702&1&11&8&7\\
859&819&1&10&12&2\\
2237&2223&1&8&2&10
\end{array}
$$
The integers in the second column all have 13-adic valuation one. The determinant of the four rows is 6 modulo 13. Exact point counts and group law give the rows, and Lean checks the inverse matrix. The four points consequently give a basis of $A/13A$, and the combined reduction map on that quotient is an isomorphism. [Replay](../selmer_localization_234446.py) · [Lean certificate](../SelmerRankObstruction.lean)

For each of these $\ell$, multiplication by $13^n$ is invertible on the formal group in $E(\mathbb Q_\ell)$, so
$$
E(\mathbb Q_\ell)/13^nE(\mathbb Q_\ell)\simeq E(\mathbb F_\ell)/13^nE(\mathbb F_\ell)\simeq\mathbb Z/13
\qquad(n\ge1).
$$
Local Kummer identifies the vanishing of the localized class with vanishing in this quotient. The four localization maps on $A/13^nA$ are therefore the reduction onto $A/13A$ followed by the same matrix at every level. If $\operatorname{Sel}^{\mathrm{str}(S)}_{13^n}$ requires zero localization at $S=\{443,677,859,2237\}$ and keeps the ordinary Kummer conditions elsewhere, this gives the exact equality
$$
\operatorname{Sel}^{\mathrm{str}(S)}_{13^n}(E/\mathbb Q)
\simeq 13A/13^nA\simeq(\mathbb Z/13^{n-1})^4.
$$
The first group is zero at $n=1$, and the growth exponent is four. The inverse limit with the multiplication-by-13 coefficient transitions is $13(A\otimes\mathbb Z_{13})$, still of rank four. Under the inclusions of finite torsion representations, the direct limit has corank four.

## Four primes can kill any prescribed finite level

For each $n\ge1$, one can also choose a new set $S_n$ of four good primes, different from 13, for which $\operatorname{Sel}_{13^n}^{\mathrm{str}(S_n)}(E/\mathbb Q)=0$. The choice depends on $n$.

Put $p=13$, $V=E[p]$ and $K_\infty=\mathbb Q(E[p^\infty])$. Mazur's semistable surjectivity at 13, the lifting lemma and the cyclotomic determinant give $\operatorname{Gal}(K_\infty/\mathbb Q)=\operatorname{GL}_2(\mathbb Z_p)$. Choose compatible division points of the four $P_i$. Their Kummer cocycles restrict to a homomorphism $\operatorname{Gal}(\overline{\mathbb Q}/K_\infty)\to T_p(E)^4$. Its residual image is a $\operatorname{GL}_2(\mathbb F_p)$-submodule of $V^4$. If the image were proper, the semisimple module $V^4$ and $\operatorname{End}_{\operatorname{GL}_2(\mathbb F_p)}(V)=\mathbb F_p$ would give a nonzero linear combination of the four cocycles restricting to zero. By inflation–restriction it would come from $H^1(\operatorname{GL}_2(\mathbb Z_p),V)=0$. This vanishing follows from Sah's calculation for the central scalar $-I$, whose action minus the identity is the invertible scalar $-2$. This contradicts independence of $P_i$ in $A/pA$. The compact Kummer image in $T_p(E)^4$ is a closed $\mathbb Z_p$-submodule, and surjectivity modulo $p$ gives the full image by Nakayama. [Kummer theory and Sah's lemma](https://arpi.unipi.it/bitstream/11568/1115328/13/explicit_open_image.pdf) · [Lean central-scalar calculation](../SelmerRankObstruction.lean)

For each coordinate $i$ and level $n$, choose a Frobenius class in the finite extension generated by $E[p^n]$ and the four $p^n$-division points. The full image supplies an element fixing $E[p^n]$ whose translations are zero except at coordinate $i$, where the translation has order $p^n$. Chebotarev supplies distinct good primes with these classes. Conjugation applies a common invertible linear transformation to the translations and preserves their orders. The local Kummer classes at such a prime are unramified, and evaluation at Frobenius takes values in $E[p^n]/(\mathrm{Frob}-1)E[p^n]=E[p^n]$. Thus the selected prime for $i$ forces the $i$th coefficient of a global Kummer class to vanish modulo $p^n$. The four points generate $A/p^nA$ by their basis modulo $p$. This kills the entire finite Selmer group since $\Sha[p^\infty]=0$.

For any fixed finite set of primes $S$ away from $p$, the finite $p$-primary quotients of the local point groups have a common exponent bound $p^c$. This follows from their open pro-$\ell$ subgroups and finite quotients. Thus $p^c A/p^n A$ satisfies the strict $S$-conditions for every $n\ge c$, and the groups still grow with exponent four. The moving choice of primes can force zero at arbitrarily high finite levels without lowering the rational Selmer dimension.

## Limits of strict localization in general

Let $V_p=T_p(E)\otimes_{\mathbb Z_p}\mathbb Q_p$. At any finite prime $\ell\ne p$, $E(\mathbb Q_\ell)$ has an open pro-$\ell$ subgroup of finite index. Its rational $p$-power torsion is finite, so $H^0(\mathbb Q_\ell,V_p)=0$. The Weil pairing identifies $V_p^\vee(1)$ with $V_p$, giving $H^2(\mathbb Q_\ell,V_p)=0$ by Tate local duality. The local Euler characteristic at $\ell\ne p$ is zero and gives $H^1(\mathbb Q_\ell,V_p)=0$. Real-place $H^1$ also vanishes, since the order of the real Galois group is invertible in $\mathbb Q_p$. Thus these places impose no strict conditions on the rational Selmer space. [Tate duality and the Euler characteristic in arithmetic of elliptic curves](https://cjhb.site/Files.php/books/Differential%20Geometry/04_Curves_and_Surfaces/Arithmetic%20Theory%20of%20Elliptic%20Curves%20-%20J.%20Coates.pdf)

At $p$ the local Kummer subspace has dimension one by the formal logarithm. Replacing that subspace by zero can decrease the dimension of $H^1_f(\mathbb Q,V_p)$ by at most one. A non-torsion rational point has nonzero local logarithm, so the decrease is exactly one when the Mordell–Weil rank is positive. Lean checks the rank bound for the linear localization map. In particular the Selmer dimension of 234446.a1 at $p=11$ or $13$ falls from four to three even after imposing zero at all these places. Removing a finite collection of Euler factors on the analytic side preserves the central order because each such factor is nonzero at $s=1$.

The Selmer converse of October 2026 concerns the full $p$-power Selmer group in corank zero or one. Neither the zero group at the first restricted descent nor the dimension-three strict rational group supplies that premise for 234446.a1. A new comparison still has to connect its genuine rank-four Selmer space to the complex second derivative. [The Selmer converse for elliptic curves at every prime](https://github.com/openai/math/tree/main/preprints/The-Selmer-converse-for-elliptic-curves-at-every-prime-October-7-2026)

## An arithmetic rank residue from Kummer Frobenius data

Let $p\ge5$ and suppose the $p$-adic representation of $E/\mathbb Q$ has image $\mathrm{GL}_2(\mathbb Z_p)$. Write $r=\operatorname{rank}E(\mathbb Q)$ and take $P_1,\ldots,P_r$ lifting a basis of $E(\mathbb Q)/pE(\mathbb Q)$. There is no rational $p$-torsion by irreducibility, so they give a basis modulo $p^n$ for every $n$. The Kummer argument above applies with $r$ points. The finite Galois group acting on their $p^n$-division points is $(E[p^n])^r\rtimes\mathrm{GL}_2(\mathbb Z/p^n)$, because its translation group and linear projection are both full. This holds for $p=13$ on 234446.a1 with the four displayed points. [Kummer reductions and Chebotarev](https://orbilu.uni.lu/bitstream/10993/34414/1/1612.02847.pdf)

For a good prime $\ell\ne p$, consider the conditions
\[
\ell\not\equiv1\pmod p,\qquad p^n\mid \#E(\mathbb F_\ell).
\]
The linear Frobenius $A$ modulo $p^n$ then satisfies $\det(I-A)=0$ and has distinct eigenvalues $1$ and $\det A$ modulo $p$. Its characteristic polynomial is $(X-1)(X-\det A)$ and the two roots differ by a unit. The spectral idempotents split the module into free lines, so the cokernel of $I-A$ over $\mathbb Z/p^n$ is free of rank one. The rank-one quotient is the obstruction to a fixed point on a division torsor. If Frobenius on the torsor of $P_i$ is $x\mapsto Ax+v_i$, a fixed point exists exactly when $v_i$ is zero in this cokernel. Outside finitely many primes for each level, this says exactly that the reduction of $P_i$ belongs to $p^n E(\mathbb F_\ell)$.

For a fixed linear matrix each translation is uniform, so the fraction with every $P_i$ divisible by $p^n$ is $p^{-nr}$. The linear density of the two displayed conditions is
\[
\delta_n=\frac{p-2}{(p-1)^2}\,p^{1-n}.
\]
At level one, each of the $p-2$ choices of the second eigenvalue gives one conjugacy class with centralizer of size $(p-1)^2$. Each further lift satisfying the determinant-zero condition has relative density $1/p$, because at least one cofactor of $I-A$ is a unit modulo $p$. In a one-digit lift the new condition is a nonzero linear equation on the four digits. All conditions are invariant under conjugation in the full affine group, so Chebotarev gives the natural density $\rho_n=\delta_np^{-nr}$ for the primes also meeting the division condition on all points. The ratio $\rho_{n+1}/\rho_n=p^{-(r+1)}$ recovers the rational rank. For 234446.a1 the exact density is $(11/144)13^{1-5n}$.

The same exponent occurs as a residue involving traces. For an integer $a$ let $[a]_{p^n}$ be its balanced representative modulo $p^n$, in $[-(p^n-1)/2,(p^n-1)/2]$. Within the linear condition, the determinant is uniform on the residues $d$ that are units and satisfy $d\not\equiv1\pmod p$. For each such $d$ the matrices form one conjugacy class with the same diagonal centralizer. Their trace is $1+d$. The excluded trace residues modulo $p$ are 1 and 2. The sum of all balanced representatives is zero, and each excluded block has sum $p^{n-1}$ times its representative 1 or 2 by symmetry of the block. Thus the conditional mean trace is $-3/(p-2)$, independent of the level. The divisibility condition retains the same fraction for every linear matrix, so this is still its conditional mean. [Lean balanced-block calculation](../SelmerRankObstruction.lean)

Let $\mathcal P_n$ be the primes meeting all the conditions above, and put $J_n(s)=\sum_{\ell\in\mathcal P_n}[a_\ell]_{p^n}(\log\ell)\ell^{-s}$ for $\operatorname{Re}s>1$. Weighted Chebotarev and partial summation give the exact real boundary limit
\[
\lim_{s\downarrow1}(s-1)J_n(s)=-\frac{3}{(p-1)^2}p^{1-n(r+1)}.
\]
In fact the weighted sum up to $x$ is its class-function average times $x$, plus $o(x)$. Integrating the sum against $s x^{-s-1}$ gives the displayed limit. The ratio of successive limits is $p^{-(r+1)}$, so this prime series extracts arithmetic rank from the localized rational points and the point-count trace. It uses the same point counts as the analytic prime series and additionally uses Kummer localization. [Chebotarev density theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf)

This limit is also a residue of a meromorphic germ. Expand the finite class function in irreducible characters of the affine group. For each character its prime trace series differs from the negative logarithmic derivative of the corresponding Artin $L$-function by higher prime powers and finitely many Euler factors. The difference is analytic near 1 by the bounded roots of finite-image Euler factors. Meromorphic continuation of the Artin functions by Brauer induction therefore gives the germ of $J_n$. Its residue is the boundary limit above. [Artin formalism and Brauer induction](https://math.stanford.edu/~conrad/252Page/handouts/dirdensity.pdf)

## The boundary of the unconditioned trace approximation

For comparison remove the Kummer and linear conditions and define $F_n(s)=\sum_{\ell\nmid Np}[a_\ell]_{p^n}(\log\ell)\ell^{-s}$. For each fixed $n$ this is absolutely convergent on $\operatorname{Re}s>1$. The class-function mean is zero, since multiplication of the linear matrix by $-I$ negates the balanced trace and permutes the group. Weighted Chebotarev and the same partial summation give $\lim_{s\downarrow1}(s-1)F_n(s)=0$ at every finite level.

On $\operatorname{Re}s>3/2$ the $F_n$ converge locally uniformly to the true prime trace series $F(s)=\sum_{\ell\nmid Np}a_\ell(\log\ell)\ell^{-s}$. Hasse gives equality of the traces for $\ell\le(p^n-1)^2/16$. At later primes the absolute difference is at most $4\sqrt\ell$, since the balanced representative has smallest absolute value. The tail is $O_\sigma(n p^{-2n(\sigma-3/2)})$ on each half-plane $\operatorname{Re}s\ge\sigma>3/2$ by the integer integral bound. The meromorphic continuation of $F$ near 1 has residue $1/2-r_{\rm an}$. Indeed $-L'/L$ contributes $-r_{\rm an}$, the prime-square term has residue $-1/2$, and the higher and omitted local terms are regular there. This residue is nonzero for every integer analytic order. Thus convergence to the continuation nearer 1 cannot preserve the finite-level zero boundary limits uniformly up to 1. For 234446.a1 the required residue is $-7/2$ for exact fourth-order vanishing and $-3/2$ in the double-zero case. Identifying this complex residue with the rank extracted from the Kummer series remains open. [Prime-square residue](mellin-euler-positivity-234446.md)

Under the stated full-image hypothesis, weak BSD for $E$ is equivalent to the following comparison at any one level $n\ge1$:
\[
\operatorname{Res}_{s=1} F(s)=\frac32+\log_p\left(\frac{\operatorname{Res}_{s=1} J_{n+1}(s)}{\operatorname{Res}_{s=1} J_n(s)}\right).
\]
The ratio is positive. The arithmetic side is exactly computable from the Kummer action, and the analytic side requires the full signed primes rather than their trace residues modulo a fixed $p$-power.

The [affine involution calculation](kummer-involution-prime-residues.md) obtains a second rank density for non-CM curves and an exact formula combining the corresponding CM density with the complex prime-trace residue over a division field.
