# The same fixed-weight complex averages at two ordinary primes

Let $E:y^2=x^3-57715^2x$ and let $\mathbb Q_{p,n}$ be the degree-$p^n$ layer of the cyclotomic $\mathbb Z_p$-extension of $\mathbb Q$. For either ordered pair $(p,q)=(13,29),(29,13)$, all nontrivial character twists over $\mathbb Q_{p,n}\mathbb Q_{q,1}$ have nonzero complex central value. The algebraic values of the twists with nontrivial $q$-component are $p$-adic units in the Gauss-sum normalization. The complex Fourier averages formed from these same values reconstruct $L''(E,1)$, but their valuations are exactly $-n$ at the growing prime. For $n=1$ the same algebraic Fourier average has valuation $-1$ at both $13$ and $29$.

## Cross-prime unit certificates

For a conductor $M$, use the element $\Theta_M$ with coefficient $m(a/M)$ on the residue class of $a$ and push it to any indicated quotient. The symbol $m(b)$ is integral with $m(b)=c\,\Re\mathcal F_d(b)$, where $c=\sqrt{57715}/L(y^2=x^3-x,1)$ and $\mathcal F_d$ is the Fourier primitive of the curve. Let $B_q$ be $\Theta_{q^2}$ projected to $C_q=\operatorname{Gal}(\mathbb Q_{q,1}/\mathbb Q)$, in principal exponent order. The raw exact modular-symbol buckets give the following circular products modulo $p$, with $X$ the generator of $C_q$.

| $p$ | $q$ | Coefficients of $W$ | $B_q W$ |
|---|---|---|---|
| 13 | 29 | $(9,9,12,1,1,6,5,5,6,1,1,12,9,9,0,7,4,5,12,7,9,9,9,7,12,5,4,7,0)$ | $1+4\Phi_{29}(X)$ |
| 29 | 13 | $(21,21,0,28,11,24,12,28,12,24,11,28,0)$ | $1+20\Phi_{13}(X)$ |

Thus $B_q$ maps to a unit in $\mathbb F_p[X]/\Phi_q(X)$. Also $a_{13}\equiv7$, $a_{29}\equiv19$ and their $q$-th powers are $11\bmod13$ and $3\bmod29$, respectively. [Lean checks](../CongruentMixedCyclotomic57715.lean) · [Integral symbols](congruent-cyclotomic-jet-57715.md#modular-symbols-and-their-normalization)

Write $b_j$ for the pushdown of $\Theta_{q^2p^j}$ to $C_q$, so $b_0=B_q$. The Hecke norm relations give $b_1=(a_p-\sigma-\sigma^{-1})b_0$, $b_2=a_pb_1-(p-1)b_0$, and $b_{j+1}=a_pb_j-pb_{j-1}$ for $j\ge2$. Here $\sigma$ is the image of $p$ in $C_q$. The coefficients $p-1$ and $p$ count the lifts in the norm sum before and after $p$ divides the denominator. Thus
\[
\overline b_{n+1}=
\overline a_p^{\,n-1}(\overline a_p-\sigma)(\overline a_p-\sigma^{-1})\overline B_q
\qquad(n\ge1).
\]
Both linear factors are units since $\sigma^q=1$ and $\overline a_p^q\ne1$. This makes $\overline b_{n+1}$ a unit on the nontrivial $q$-component. The wild augmentation ideal is nilpotent modulo $p$, so the full $\Theta_{q^2p^{n+1}}$ is also a unit on that component over $\mathbb Z_p$. Its values at characters of exact conductor $q^2p^{n+1}$ are therefore units. At a character of conductor $q^2$ the initial $B_q$ gives the same conclusion, and the pure $p$ characters are nonzero by the exact cyclotomic fourth-order calculation. Birch's formula and Artin factorization now give the claimed nonvanishing and preserve the central complex order of $E$ over both compositum families. [Norm relations and interpolation, Bullach–Honnor Proposition 2.4](https://dominikbullach.github.io/MazurTate.pdf#page=9) · [Pure $13$ twists](congruent-cyclotomic-jet-57715.md#exact-complex-nonvanishing-at-fixed-weight-for-the-nontrivial-twists) · [The calculation at $29$](congruent-sha-57715-p29.md)

## Joint Fourier projection and the local valuations

Put $Q=p^{n+1}$, $M=Qq^2$, with $n\ge1$. Write $\mathcal P_{p,n}$ for the characters of $\mathbb Q_{p,n}$ of exact order $p^n$, and $\mathcal P_{q,1}$ for the nontrivial characters of $\mathbb Q_{q,1}$. For $(r,pq)=1$, set
\[
A_{p,n;q,1}(r)=\frac{1}{\varphi(p^n)(q-1)}
\sum_{\substack{\eta\in\mathcal P_{p,n}\\ \chi\in\mathcal P_{q,1}}}
\eta(r)\chi(r)\,L(E,\bar\eta\bar\chi,1).
\]
In the field $F=\mathbb Q_{p,n}\mathbb Q_{q,1}$, let
\[
\theta_r=\sum_{\omega\in\Delta_p\times\Delta_q}\zeta_M^{-r\omega},
\qquad D_{p,n;q,1}(r)=\Theta_M\cdot\theta_r,
\]
where $\Delta_p,\Delta_q$ are the Teichmüller subgroups, $\Theta_M$ is projected to $\operatorname{Gal}(F/\mathbb Q)$, and the action is by Galois automorphisms. Multiplicative Fourier inversion on this Galois group and the product formula for the two character Gauss sums give
\[
D_{p,n;q,1}(r)=c\,\varphi(M)A_{p,n;q,1}(r).
\]
Indeed the additive Gauss transform of an imprimitive character vanishes at the unit frequency $r$. Each primitive character contributes the product of its Gauss sum and the conjugate Gauss sum, equal to $M$ because the characters are even. The primitive-character count divided by the full group order is $\varphi(M)/M$. This proves the normalization and algebraicity of $c A_{p,n;q,1}(r)$. [Single-prime calculation and convention](congruent-principal-twist-reconstruction.md#the-complex-reconstruction)

The prime $p$ is inert in the degree-$q$ field $\mathbb Q_{q,1}$, because $13^{28}\equiv697\pmod{29^2}$ and $29^{12}\equiv40\pmod{13^2}$. Hence $F$ has one prime over $p$, with residue field $\mathbb F_{p^q}$. By Chinese remaindering, $\theta_r$ is a product of a tame period $\theta_p$ for $Q$ and a tame period $\theta_q$ for $q^2$, each with a unit frequency. Modulo the prime above $p$, $\theta_p$ is $p-1$. The factor $\theta_q$ is nonzero in the residue field and has trace zero. To see this, its trace is the Ramanujan sum at a unit frequency modulo $q^2$, hence zero. Its square has trace $q(q-1)$: for any unit frequency $x$, expand the trace of $(\sum_{\omega\in\Delta_q}\zeta_{q^2}^{x\omega})^2$. It is $\sum_{\rho\in\Delta_q}c_{q^2}(x(1+\rho))$ with $c_{q^2}$ the Ramanujan sum. The only nonzero term is $\rho=-1$, giving $\varphi(q^2)$. This trace is a $p$-adic unit for both pairs.

Consequently the reduction of $D_{p,n;q,1}(r)$ is $(p-1)\overline b_{n+1}\cdot\overline\theta_q$. The trace-zero subspace of $\mathbb F_{p^q}$, with its $C_q$-action, is annihilated by $\Phi_q(X)$. The unit calculation for $\overline b_{n+1}$ makes this reduction nonzero. As $v_p(\varphi(M))=n$, this proves the exact facts
\[
v_p(D_{p,n;q,1}(r))=0,\qquad
v_p(c A_{p,n;q,1}(r))=-n,\qquad
v_p\!\left(\operatorname{Nm}_{F/\mathbb Q}(c A_{p,n;q,1}(r))\right)=-n p^n q.
\]
At $n=1$ either ordering gives the same algebraic average. Its norm has valuations $-377$ at both primes. The individual mixed-character Gauss-normalized values are units at both primes in this layer, even though each pure branch has a fourth-order zero at its trivial character.

The same formula tests finite sums of the averages with coefficients in $\mathbb Z_p$. Group the coefficients by the principal classes of the frequencies in $C_q$. If the resulting vector is nonconstant modulo $p$, the sum still has valuation $-n$ after multiplication by $c$. Indeed the $q$ conjugates of $\overline\theta_q$ have trace Gram matrix $q^2 I-qJ$, where $J$ has all entries one. The off-diagonal pairing is $-q$, since now the unique multiple of $q$ in the Ramanujan-sum computation is not divisible by $q^2$. Hence the conjugates are linearly independent modulo their single relation that their sum is zero. Multiplication by the common $C_q$-operator $\overline b_{n+1}$ is invertible on their span.

## Reconstruction of the same untwisted complex derivative

Keep $q$ and a character $\chi\in\mathcal P_{q,1}$ fixed. Apply the principal-branch Fourier calculation to the weight-two form of the Dirichlet twist $E\otimes\bar\chi$. Its coefficients are $a_j\bar\chi(j)$ and its fixed tame level is prime to $p$. Its Fricke transform need not be scalar times the original form, but is a fixed newform with the same Fourier growth. In the rational Fricke split at $a/Q$ the modular transformation from the cusp $0$ can be chosen with lower right entry $Q$. The nebentype therefore adds a factor of modulus one independent of $a$, and the reflected term still has a prime-power Kloosterman bound. The uniform direct and reflected errors remain $O_E(Q^{-1/16})$ and $O_E(Q^{-3/16})$. In the tame projection the orders of $\Delta_p$ divide $p-1$, and the degrees of their cyclotomic polynomials are at most $12$ for both primes. A nontrivial tame frequency other than $1$ and $-1$ therefore has least positive index $\gg_p Q^{1/12}$ whenever $r\le Q^{1/24}$, by the same cyclotomic divisibility argument. Its remaining contribution is $O_E(Q^{-1/32})$ using $|a_j|/j\ll_E j^{-3/8}$. These estimates also hold for the even part of the twisted Fourier primitive, since the characters in use are even. The resulting principal average tends to $a_r\bar\chi(r)/r$. Multiplication by $\chi(r)$ and averaging over $\chi$ give
\[
A_{p,n;q,1}(r)=a_r/r+O_E(Q^{-1/32})
\qquad ((r,pq)=1,\ r\le Q^{1/24}).
\]
[Asymmetric Fricke split and tame-frequency bounds](congruent-principal-twist-reconstruction.md#the-complex-reconstruction)

Put $J_m=\int_1^\infty e^{-2\pi mt/\sqrt{N}}(\log t)^2\,dt$ and $W_r=r\sum_{j,k\ge0}a_{p^j}a_{q^k}J_{p^jq^kr}$. The weights $W_r$ decay exponentially, and multiplicativity inserts the two missing Euler factors exactly. The positive-sign split Mellin identity now gives
\[
\Lambda''(E,1)=2\lim_{n\longrightarrow\infty}
\sum_{\substack{r\ge1\\(r,13\cdot29)=1}} W_r A_{p,n;q,1}(r)
\]
with error $O_E(Q^{-1/32})$ by the uniform estimate and the exponential tail. The limit is the same for either ordering. The Gauss formula and the integer cusp recurrence give a polynomial bound in $Q$ for all the averages, which suffices for the tail. Thus mixed ramification still recovers the fixed-weight derivative. The individual algebraic averages in either reconstruction have negative valuation at their growing prime. An inference from the fourth orders using these averages would have to explain a further cancellation for the $W_r$-weighted sum.

## Selmer descent through the layer of degree prime to $p$

The pure $q$ character unit also yields trivial nontrivial-$C_q$ summands of the $p$-primary Selmer group over $K=\mathbb Q(i)$ adjoined to the mixed towers. For a nontrivial $C_q$ character $\chi$, the Katz series for the central CM character twisted by $\chi\circ\mathrm N_{K/\mathbb Q}$ has unit augmentation. In Katz interpolation at that central character, the complex value is the same $L(E,\bar\chi,1)$ from $B_q$. Its Gauss factors at conductor prime to $p$ are units, and the complex CM and real periods differ by a unit at $p$ for this square lattice. The ordinary factors have the form $1-\alpha_p^{-1}\chi(p)^{\pm1}$ up to units, so are units by $\overline a_p^q\ne1$. This checks the unit at the center for either choice of the ordinary CM line. The Katz period and the primitive-to-imprimitive correction introduce no nonunit since the only primes omitted from the Hecke series here lie in its conductor or are the ordinary Euler factors just accounted for. [Katz interpolation and the two-variable main conjecture, Bleher et al. §3.3](https://www.math.ucla.edu/~sharifi/FRGpaper.pdf#page=17) · [Katz and real period comparison in the ordinary case](https://arxiv.org/html/2609.08431v1#S3.SS2)

For clarity, the characteristic ideal being the unit ideal alone would only give pseudo-nullity in the two-variable algebra. Let $\rho$ be the relevant finite tame character, the product of the CM line's tame character and an appropriate choice of $\chi$ or $\chi^{-1}$. It differs from both $1$ and the Teichmüller character $\omega$ by its nontrivial component at $q$. Work over the field cut out by $\rho$ and $\mu_p$, adjoined to the full $\mathbb Z_p^2$-extension of $K$. Corollary 5.2.7 of Bleher et al. gives zero for both unramified modules in the $\rho$ and $\omega\rho^{-1}$ eigenspaces because the Katz series is a unit. Their Proposition 5.2.4 then injects the one-prime ramified module in the $\rho$ eigenspace into the quotient by its characteristic ideal, which is zero for the prime matching the unit branch. The same eigenspace can be computed in any larger tame field of degree prime to $p$, by prime-to-$p$ descent. In particular one can adjoin the full tame part of the $p$-division field and the degree-$q$ field. [Corollary 5.2.7](https://www.math.ucla.edu/~sharifi/FRGpaper.pdf#page=36) · [Proposition 5.2.4](https://www.math.ucla.edu/~sharifi/FRGpaper.pdf#page=34)

The class field description of the ordinary CM Selmer group identifies its corresponding summand, after trivializing the CM line and imposing the tame idempotent, with a subgroup of the dual of this one-prime ramified module twisted back by the CM character. The local condition at the ordinary unramified line is unramified, and away from $p$ every true Selmer class is unramified. The finite-layer Selmer groups inject under restriction to $K\mathbb Q_{q,1}$ adjoined to the full $\mathbb Z_p^2$-extension, since on the ramified line tame inertia remains nontrivial and there are no global invariants. Both CM lines can be treated in this way. The trivial $C_q$ components descend integrally by restriction and corestriction because $q$ is a $p$-adic unit. Taking invariants under the quadratic extension from $K$ and combining with the pure cyclotomic results proves rank four and $\Sha[p^\infty]=0$ over $\mathbb Q_{p,n}\mathbb Q_{q,1}$ for every $n$. At the degree-$377$ field both the $13$- and the $29$-primary groups vanish. [Class field identification, Agboola–Howard Lemma 2.4.5](https://web.math.ucsb.edu/~agboola/papers/bisi_aif_2006.pdf#page=29) · [Local control of the CM lines](congruent-mixed-sha-57715.md#exact-control-of-the-cm-selmer-groups)

## A control with complex analytic order two

For $d=41$, the same exact cusp recurrence gives zero central symbol and level-$p$ mass for both $13$ and $29$. The jets through degree two are $(0,0,4)$ and $(0,0,26)$ modulo the respective primes before multiplication by the ordinary unit. The conductor is $32\cdot41^2$ and the sign is positive by the quadratic-twist sign formula. Applying directed Mellin bounds with this conductor and the Legendre character modulo $41$ gives the normalized second completed derivative in $[16.430,16.432]$. Hence this control has exact complex order two. Both cross-prime packet units also hold for this control, by the same finite circular-product test. Its normalized mixed averages have the same negative valuations as above. The pure ordinary orders distinguish the two examples, while the cross-prime unit and simultaneous mixed-average computations do not distinguish their possible complex orders. [Exact cusp replay](../congruent_cyclotomic_jet.c) · [Lean cross-prime checks for the control](../CongruentMixedCyclotomic57715.lean) · [Method for the directed Mellin bounds](../mellin_congruent_57715.py)
