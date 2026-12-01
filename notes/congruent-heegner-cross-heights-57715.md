# Cross-heights and Heegner augmentation over the auxiliary field

For $E=E_{57715}$ and $F=\mathbb Q(\sqrt{-4825799})$, the ordinary anticyclotomic height has rank two at both $13$ and $29$. The genuine anticyclotomic Heegner class has augmentation order at least three at both primes, and the squared Bertolini–Darmon–Prasanna function has order at least six. At $13$ the leading Heegner class is detected by at least one of its formal logarithm and its cyclotomic self-height. [Auxiliary field and rank-one companion](congruent-heegner-companion-57715.md) · [Exact replay](../heegner_cross_heights_57715.py) · [Lean finite arithmetic](../CongruentHeights57715.lean)

## Evaluating the denominator contribution without factoring it

Write $D=-4825799$, $h_F=3560$ and $\omega=(1+\sqrt D)/2$. Choose the local square root of $D$ congruent to $3$ at $13$ and to $2$ at $29$. Let $Q$ be the companion generator after transport into $E(F)$ and take $S=m(P_i+Q)$ for $m=20$. The full rational $2$-torsion bounds the reduction exponent by half the group order, which is $20$ at $13$ and $40$ at $29$. This puts the multiple in the formal group at both places, and $20$ also clears the bad component groups. The plus and minus diagonal anticyclotomic heights vanish. By Balakrishnan et al., the cross-height is the negative of their scalar height of $S$ divided by $m^2$. We replace their normalizing factor $1/p$ by $1/\log_p(1+p)$, a unit change of the anticyclotomic variable. [Anticyclotomic height formula, Proposition 2.4 and (15)](https://math.bu.edu/people/jbala/ShadowLines.pdf#page=6)

If $x(S)=(A+B\omega)/M$, the ideal $J=(M,A+B\omega)$ equals $M(1,x(S))$. Thus the denominator ideal of $x(S)$ is $MJ^{-1}$, which agrees with $\bar J$ up to a rational factor. Let $\alpha$ generate $J^{h_F}$. The denominator term in Proposition 2.4 is then $\log_p(\alpha/\bar\alpha)/(2h_F)$ before applying the common generator normalization. The local term is the logarithm of the ratio of the two formal parameters $-x(S)/y(S)$ modulo $p^3$, since $\sigma(t)/t=1+O(t^4)$ on these square-CM models. The $p$-powers in each evaluation can be stripped before taking its unit logarithm.

The replay computes $J$ by integer lattice operations on the four generators $M,M\omega,A+B\omega,(A+B\omega)\omega$. It represents each primitive ideal by $(a,(b+\sqrt D)/2)$, with rational scalings omitted since they cancel in the logarithmic difference. Reducing a form from $(a,b,c)$ to $(c,-b,a)$ gives the principal scalar $(b+\sqrt D)/(2c)$, so only the local quotient of the two embeddings of $b+\sqrt D$ has to be recorded. Repeated squaring with this reduction principalizes $J^{h_F}$ without constructing its large generator. The replay checks that the final reduced class is the identity, that the recorded valuation difference agrees with that of the denominator ideal, and that independently reducing conjugate point ideals negates the cross-height.

## The first radicals

In the four-point rational basis, put $v_i=h_{\rm ac}^F(P_i,Q)$ with the above normalization. Write $H$ and $\ell$ for the previous normalized cyclotomic height and divided logarithm on that basis. Both $v$ and $\ell$ are primitive, and independent modulo each prime. The data are

| Prime | Cross-height vector modulo $p^2$ | Cyclotomic determinant on $\ker v^{\mathsf T}$ modulo $p^2$ | $v^{\mathsf T}H^{-1}v\bmod p^2$ |
|---|---|---:|---:|
| $13$ | $(28,164,78,16)$ | $43$ | $37$ |
| $29$ | $(396,105,789,167)$ | $649$ | $171$ |

The ternary determinant uses $e_j-(v_j/v_1)e_1$ for $j=2,3,4$. The contraction follows by the adjugate formula. In particular the full ordinary first anticyclotomic height has rank exactly two, and its radical consists precisely of the rational three-plane $\ker v^{\mathsf T}$ inside the plus eigenspace. In the mixed strict-relaxed pairing the alternating form $v\ell^{\mathsf T}-\ell v^{\mathsf T}$ also has rank exactly two. Its radical on the plus coordinates is the binary space $W=\ker v^{\mathsf T}\cap\ker\ell^{\mathsf T}$.

At each prime choose the two basis vectors of $W$ by setting the last two coordinates to $(1,0)$ and $(0,1)$. At $13$ they are $(19,122,1,0)$ and $(62,80,0,1)$ modulo $169$. At $29$ they are $(704,365,1,0)$ and $(102,687,0,1)$ modulo $841$. Their cyclotomic Gram matrices are
\[
\begin{pmatrix}147&99\\99&94\end{pmatrix}\pmod {169},
\qquad
\begin{pmatrix}587&137\\137&579\end{pmatrix}\pmod {841}.
\]
The first determinant is $130\bmod169$, of valuation one, and the first diagonal entry is a unit. Completing the square shows that this binary form is anisotropic over $\mathbb Q_{13}$, since a nonzero isotropic vector would make the negative determinant a square. At $29$ the determinant is $683\bmod841$, and its negative is $10^2\bmod29$. The binary form there is split by Hensel's lemma.

## Augmentation of the genuine Heegner class

The residual representation over $\mathbb Q$ is irreducible at each prime: inertia at $p$ distinguishes the two CM lines over $\mathbb Q(i)$ and complex conjugation interchanges them. It is also irreducible over $F$, since $p$ splits in $F$ and $F$ is distinct from $\mathbb Q(i)$. These facts and the verified Heegner hypothesis give the hypotheses of Burungale–Castella–Skinner, Theorems 1.2.2(a) and 1.2.4(a). The residual image need not be surjective for these rational characteristic-ideal equalities. [Burungale–Castella–Skinner, Theorems 1.2.2 and 1.2.4](https://web.math.ucsb.edu/~castella/BCS-print.pdf#page=3) · [Application to residually dihedral primes, Calonge Fabregat §7.6](https://arxiv.org/html/2611.09192v1#S7.SS6)

Complete the ordinary anticyclotomic Selmer complex at its rational augmentation $V=0$. Its minimal presentation is a square differential of size five, since the two base cohomology groups are the rank-five Mordell–Weil space and its dual. The coefficient of $V$ has rank two by the computed first height. The ordinary Selmer dual has rank one over the Iwasawa algebra by Theorem 1.2.2(a). Therefore its elementary divisors over $\mathbb Q_p[[V]]$ consist of one free factor, exactly two factors with exponent one, and two with exponents at least two. The torsion characteristic series has order at least six. If $e$ is the order of the Heegner class $\kappa_\infty$ in the rank-one compact Selmer group, the same theorem identifies the torsion order with $2e$. This gives $e\ge3$. Applying Theorem 1.2.4(a) to the mixed presentation, whose four elementary divisors have two exponents one and two of at least two, gives $\operatorname{ord}_V L_{\rm BDP}\ge6$. Both conclusions use characteristic-zero completion and assert the augmentation orders of the genuine classes and series.

The ordinary two-variable theorem applies too. For the set of vexing primes in Theorem 1.4.1 of the same paper, a prime split in $\mathbb Q(i)$ gives a diagonal local representation. At a good inert prime $q\equiv-1\bmod p$ the trace is zero, and the Frobenius eigenvalues reduce to $1$ and $-1$, giving a reducible local representation. The remaining potentially relevant bad CM-nonsplit primes are $2$ and $7$, neither of which is $-1$ modulo $13$ or $29$. Thus there are no vexing primes. The full ordinary determinant from the auxiliary-field calculation now gives the initial quintic of the genuine Perrin–Riou series up to a scalar, with both displayed coefficients $[U^5]$ and $[U^3V^2]$ nonzero. [Burungale–Castella–Skinner, Theorem 1.4.1](https://web.math.ucsb.edu/~castella/BCS-print.pdf#page=5)

## The leading class has two detectors at 13

Let $P_e$ be the specialization of $V^{-e}\kappa_\infty$. Derived base change identifies the quotient of the degree-one Iwasawa group modulo $V$ with a subspace of the base Selmer group, and it lands in the kernel of the first anticyclotomic Bockstein. Thus $P_e\ne0$ belongs to $\ker v^{\mathsf T}$ in the plus eigenspace. Castella–Hsieh explicit reciprocity makes the degree-$e$ term of the square root $\mathscr L_{\rm BDP}$ proportional to the formal logarithm of $P_e$. The augmentation factor is nonzero since neither $\alpha$ nor $\beta$ equals one. Howard's Iwasawa Gross–Zagier formula makes the degree-$2e$ term of $\partial_U L_{\rm PR}(0,V)$ proportional to the cyclotomic self-height of $P_e$. Its factor comes from $V^e(V^\iota)^e$ in the sesquilinear pairing. If the first test is zero at $13$, then $P_e$ lies in the anisotropic binary space $W$, so the second test is nonzero. Consequently at $13$
\[
e=\min\left\{\operatorname{ord}_V\mathscr L_{\rm BDP},\ 
\tfrac12\operatorname{ord}_V\partial_U L_{\rm PR}(0,V)\right\}.
\]
An exact computation of either degree-three square-root term or degree-six normal derivative term could therefore certify $e=3$. The remaining complex comparison is still $L^{(3)}(E/F,1)=0$, equivalently $L''(E_{57715},1)=0$. [Howard, Theorem B](https://www.cambridge.org/core/journals/compositio-mathematica/article/iwasawa-theoretic-grosszagier-theorem/2A156141E179B3168F2E9B3BC5E25C35) · [Reciprocity normalization and augmentation factor, §7.2](https://arxiv.org/html/2611.09192v1#S7.SS2)
