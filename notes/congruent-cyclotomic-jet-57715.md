# Exact ordinary cyclotomic order for the rank-four curve at 57715

Let $E:y^2=x^3-57715^2x$ and $p=13$. Independent rational points and Monsky descent give $\operatorname{rank}E(\mathbb Q)=4$. The residue of the fourth coefficient of the ordinary cyclotomic $p$-adic $L$-function can be computed using modular symbols of denominator $p^2$. The coefficient is a $13$-adic unit, so the cyclotomic series generates $(T^4)$ in $\mathbb Z_{13}[[T]]$. This gives $\Sha(E/\mathbb Q)[13^\infty]=0$, with the same vanishing and Mordell–Weil rank four in every finite layer of the $13$-cyclotomic extension. All nontrivial finite-order cyclotomic $13$-power characters also give nonzero complex central twist values. [Rational rank, Tunnell and complex order bounds](congruent-rank-four-57715.md)

## Modular symbols and their normalization

For the base curve $E_1:y^2=x^3-x$ of conductor $32$, put
\[
V(r)=L(E_1,1)^{-1}\sum_{n\ge1}\frac{a_n(E_1)}n e^{2\pi i n r}
\]
at rational cusps by radial limit. Its Fourier support is $n\equiv1\bmod4$, and the positive-sign Fricke relation gives
\[
V(0)=1,\qquad V(r+1/4)=iV(r),\qquad V(r)=1-V(-1/(32r))\quad(r\ne0).
\]
The first two give $V(1/4)=i$, so $V(-1/8)=1-i$. For $r=x/(4n)$ with $n>0$, write $x=kn+b$ with $-n/2\le b<n/2$. Remove $k$ quarter turns. For $b=0$ or $2b=-n$, use the two base cases. Otherwise the inversion replaces $(b,n)$ by $(-\operatorname{sgn}(b)n,2|b|)$. The denominator strictly decreases, so every $V(r)$ is an exact Gaussian integer. The recurrence works on unreduced pairs as well. The proof of these identities and of the evaluator is already available in the Lean reduction for this family. [Evaluator and its correctness proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H1.lean)

Let $d=57715$ and let $\chi(b)=(b/d)$ be the primitive quadratic character of discriminant $-d$. The twist by $-d$ is the same short model as the twist by $d$. The Gauss identity applied to the base Fourier primitive gives
\[
\sum_{b\bmod d}\chi(b)V(r+b/d)=i\sqrt d\,\frac{\mathcal F_d(r)}{L(E_1,1)},
\qquad \mathcal F_d(r)=\lim_{y\downarrow0}\sum_{n\ge1}\frac{a_n(E)}n e^{2\pi i n(r+iy)}.
\]
The imaginary part of the left side is therefore the integral symbol $m(r)=\sqrt d\,\Re\mathcal F_d(r)/L(E_1,1)$. It is a $13$-adic unit multiple of the usual plus symbol. Indeed the real scaling $(x,y)\mapsto(dx,d^{3/2}y)$ multiplies the pulled-back short differential by $1/\sqrt d$. Passing from the displayed short models to global minimal Néron differentials adds rational factors that are units at $13$: both short models are already minimal at that prime by good reduction. The real base period divided by $L(E_1,1)$ is $4$ with the square-lattice period convention of Zhao and Qiu, and changing between the least positive real period and the sum of the two real components introduces only a factor of two. Thus changing the symbol normalization preserves the unit fourth coefficient. [Zhao–Qiu, exact base period](https://www.impan.pl/shop/en/publication/transaction/download/product/83450#page=9)

## The finite augmentation calculation

Write $\alpha$ for the $p$-adic unit root of $X^2-a_p X+p$. At $p=13$, direct point counting gives $a_p=-6$ and $\alpha^{-1}\equiv2\bmod13$. The ordinary distribution at a unit residue $a\bmod p^2$ is
\[
\alpha^{-2}\left[m(a/p^2)-\alpha^{-1}m(a/p)\right]
\]
up to the unit symbol normalization above. On the quotient by tame units choose $1+p$ as generator and $T=(1+p)-1$ in the group ring. The exponent of $a$ in the quotient modulo $p^2$ is $t(a)\equiv-(a^{p-1}-1)/p\pmod p$. For each $t$ the correction $\sum_{t(a)=t}m(a/p)$ equals the same sum $\sum_{a\in\mathbb F_p^\times}m(a/p)$, since each bucket contains one lift of every nonzero residue. Here that common sum is exactly zero. Even without this equality, the correction affects only degree $p-1$ modulo $p$ since $\sum_{t=0}^{p-1}(1+T)^t\equiv T^{p-1}\bmod p$.

The exact raw buckets $B_t=\sum_{t(a)=t}m(a/p^2)$ in exponent order $0,\ldots,12$ are
\[
(-3584,832,3536,952,-768,-2208,2480,-2208,-768,952,3536,832,-3584).
\]
Since $(1+T)^p-1=T^p$ modulo $p$, the quotient determines all coefficients below degree $p$. The coefficient vector through degree four of $\sum_t B_t(1+T)^t$ in $\mathbb F_{13}[T]$ is $(0,0,0,0,8)$, and the fourth stabilized coefficient in this raw symbol normalization is $\alpha^{-2}\cdot8\equiv6\bmod13$. The ordinary distribution is computed with exact integer recurrences, and Lean checks the conversion of the supplied integer buckets to the residue jet. The same executable reproduced the published Left to Solve control for $d=635177$ at $5$ exactly, including raw buckets $(1880,1880,128,-4016,128)$ and jets $(0,0,3,1,3)$ before the common ordinary factor $\alpha^{-2}$. [C replay](../congruent_cyclotomic_jet.c) · [Lean residue certificate](../CongruentCyclotomicJet.lean) · [Left to Solve control](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD/agent.txt)

## Selmer consequences over every cyclotomic layer

The cyclotomic Iwasawa main conjecture for CM curves is Rubin's theorem here. The arithmetic Selmer corank at the base is at least four by the rational points. Restriction injects the base Selmer group into the invariants at infinity, since $E(\mathbb Q_\infty)[13^\infty]=0$. For this last fact $\#E(\mathbb F_3)=4$ first gives $E(\mathbb Q)[13]=0$. A nonzero invariant $13$-torsion space over $\mathbb Q_\infty$ would then be a nonzero $\mathbb F_{13}$-representation of a finite $13$-group with zero fixed space, which is impossible. Localization of the torsion Selmer dual at $(T)$ bounds the corank of its specialization by the order of its characteristic series. Thus the lower four coefficients of $L_{13}(E,T)$ vanish exactly, and the unit fourth coefficient gives
\[
L_{13}(E,T)=T^4 U(T),\qquad U(T)\in\mathbb Z_{13}[[T]]^\times.
\]
The theorem applies at this prime since it is good ordinary and split. Frobenius at $11$ has characteristic polynomial $X^2+11$ modulo $13$, whose discriminant is a nonsquare. In particular $E[13]$ is irreducible, so the comparison with the modular-parametrization normalization in Rubin's theorem is also a unit comparison by Banwait's Lemma 3.6. [Rubin, Theorem 12.3](https://link.springer.com/article/10.1007/BF01239508) · [Identification with the ordinary cyclotomic symbol series](https://arxiv.org/html/2609.08431v1#S3.SS2)

Let $S_\infty=\operatorname{Sel}_{13^\infty}(E/\mathbb Q_\infty)$ and $X=S_\infty^\vee$. Its characteristic ideal is $(T^4)$, so the Iwasawa structure theorem makes $X$ finitely generated over $\mathbb Z_{13}$ of rank four. Greenberg's Proposition 4.14 gives no nonzero finite $\Lambda$-submodule, because the Selmer group is $\Lambda$-cotorsion and $E(\mathbb Q)[13]=0$. The $\mathbb Z_{13}$-torsion of $X$ is finite and $\Lambda$-stable, so $X$ is free of rank four over $\mathbb Z_{13}$. The image of the base Mordell–Weil part $(\mathbb Q_{13}/\mathbb Z_{13})^4$ in $S_\infty$ is injective, and an injection between two copies of this group is surjective by duality over $\mathbb Z_{13}$. Hence all of $S_\infty$ comes from the rational Mordell–Weil group and the Galois action is trivial. The same restriction injection applies to the Selmer group at every finite layer. Its Mordell–Weil subgroup already fills $S_\infty$ from the four rational points, so each layer has rank four and trivial $13$-primary Tate–Shafarevich group. [Greenberg, Proposition 4.14](https://arxiv.org/pdf/math/9809206#page=52)

Over $\mathbb Q_n(i)$ the rank is eight and the $13$-primary Tate–Shafarevich group is still zero. The two idempotents for this quadratic extension decompose the rank and the odd-primary Selmer groups into the original curve and its twist by $-1$, which is the same model. Also, the full two-variable Katz function at the base central character has **exact** total order four. The two-variable Selmer argument gives the lower bound, and the cyclotomic restriction, of exact order four by this calculation and the unit comparison, gives the upper bound. [Two-variable augmentation lower bound](katz-critical-moments.md#selmer-duality-forces-the-mixed-cubic-to-vanish)

There is a local presentation of the full two-variable Selmer dual that follows from this order. Let $M$ be its completion at the characteristic-zero augmentation and write the ring as $R=\mathbb Q_{13}[[T,S]]$ with $S$ anticyclotomic. The previous depth calculation gives a minimal square presentation by a matrix $C$. Its determinant restricts at $S=0$ to a unit times $T^4$. It annihilates $M$, and Weierstrass preparation in $T$ shows that $M$ is finite over $\mathbb Q_{13}[[S]]$. The reduced presentation matrix $C(T,0)$ is injective since its determinant is nonzero. Applying the snake lemma to multiplication by $S$ on the original presentation proves that $M$ has no $S$-torsion. Thus it is free over $\mathbb Q_{13}[[S]]$, of rank four because $M/SM$ has length four over $\mathbb Q_{13}[[T]]$. The base specialization has dimension at least four, so $M/SM$ is killed by $T$.

In a basis over $\mathbb Q_{13}[[S]]$, the action of $T$ is therefore given by $S M_1+S^2M_2+\cdots$ on a four-dimensional module. The characteristic series is the determinant of $T$ times the identity minus this matrix, up to a unit. The homogeneous quartic term is a unit multiple of $\det(TI-SM_1)$. Cyclotomic reflection makes this quartic even in $T$, fixing the trace and third elementary symmetric coefficient of $M_1$ to zero. This isolates two further quartic coefficients in the full $13$-adic Katz function.

## Exact complex nonvanishing at fixed weight for the nontrivial twists

If a finite-order cyclotomic character $\eta$ has order $13^n>1$, it takes the topological generator to a primitive $13^n$th root $\zeta$. Every factor in the cyclotomic interpolation formula is nonzero except for the possibly vanishing complex twist value itself. Since $U(\zeta-1)$ is a unit, the formula gives
\[
L(E,\bar\eta,1)\ne0,\qquad
v_{13}\left(\iota_{13}\left(\frac{\tau(\eta)L(E,\bar\eta,1)}{\Omega_E^+}\right)\right)
=\frac{4}{12\cdot13^{n-1}}.
\]
Here $\tau$ is the complex Gauss sum of the primitive even Dirichlet character of conductor $13^{n+1}$, and the remaining ordinary interpolation factor is a power of $\alpha$, a unit. The displayed ratio is algebraic by the modular symbol formula. Artin formalism therefore gives the same central complex order in every finite cyclotomic layer as at the base. The alternatives two and four for the original complex central order remain open. [Ordinary interpolation, §2.2](https://arxiv.org/html/2609.08431v1#S2.SS2)

The normalized twisted central value belongs to $\mathbb Q(\zeta)$, since its modular-symbol expression is a sum of values of $\eta$ with rational coefficients. The norm of this algebraic number to $\mathbb Q$ has $13$-adic valuation exactly four. All conjugates at the unique prime over $13$ have the displayed valuation, and their number is $12\cdot13^{n-1}$. This gives a fixed-weight family of norms with constant valuation at arbitrarily high conductor.

The recent unrestricted low-Selmer-corank preprint concerns coranks zero and one. Its auxiliary quadratic construction arranges a one-dimensional Selmer group and reduces the conclusion to non-torsion of a conductor-one Heegner trace. For this positive-sign curve, any companion twist of sign minus with a simple central zero would instead make the order of the product at least three. Gross–Zagier then gives zero height for the conductor-one trace, regardless of the unresolved choice between complex orders two and four for $E$. The rank-four calculation does not supply the different fixed-weight complex formula that would distinguish those two possibilities. [Low-corank preprint, arithmetic reduction](https://github.com/openai/math/blob/main/preprints/The-Selmer-converse-for-elliptic-curves-at-every-prime-October-7-2026/build/sections/02-reduction.tex)
