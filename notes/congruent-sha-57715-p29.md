# A second exact ordinary prime for the rank-four curve at 57715

Let \(E:y^2=x^3-57715^2x\) and \(p=29\). The \(29\)-adic cyclotomic \(L\)-function is \(T^4 U(T)\) with \(U\) a unit and \(U(0)=3\bmod29\) in the total-real-period normalization. The \(29\)-primary Tate–Shafarevich group is trivial over \(\mathbb Q\) and every layer of its \(29\)-cyclotomic extension. The target and the level-32 reference form have the same ordinary Euler factor at this prime. Thus the two curves can be compared without the distinct Euler factors responsible for the earlier mixed-space cancellation at \(13\). [The rank and real period](congruent-height-pencil-57715.md) · [Why matching Euler factors matters](mellin-ordinary-sign-obstruction.md#comparison-at-a-common-splitting-prime)

## Exact fourth coefficient

The residue \(57715\bmod29=5\) is a square, namely \(11^2\bmod29\), so the reductions of \(E\) and \(y^2=x^3-x\) over \(\mathbb F_{29}\) are isomorphic. Their trace is \(-10\) and the reduction order is \(40\), so \(29\) is split ordinary and nonanomalous. The exact Gaussian modular-symbol recurrence gives central symbol zero and level-\(29\) mass zero. At denominator \(29^2\), the raw buckets in principal exponent order are
\[
\begin{split}
(&-16,3672,-240,-936,4176,5488,-8936,-192,-3488,-192,-8936,5488,\\
 &4176,-936,-240,3672,-16,-6032,4016,1744,-128,-2496,1624,1624,\\
 &-2496,-128,1744,4016,-6032).
\end{split}
\]
Here \(1+29\) is the topological generator. The first five coefficients modulo \(29\) before multiplying by the ordinary unit are \((0,0,0,0,22)\). The inverse of the ordinary unit root reduces to \(26\), and the raw symbol is eight times the total-period-normalized one. Thus the fourth coefficient is \(26^2\cdot 22/8\equiv3\bmod29\). This is the same conductor-\(p^2\) computation as at \(13\); the ordinary subtraction contributes no term in these degrees because the level-\(p\) mass is zero. [Modular-symbol method](congruent-cyclotomic-jet-57715.md#the-finite-augmentation-calculation) · [Lean bucket check](../CongruentCyclotomicJet.lean)

For the Iwasawa normalization, the residual representation is irreducible over \(\mathbb Q\), since the polynomial of Frobenius at \(3\) is \(X^2+3\) modulo \(29\) and \(-3\) is not a square there. Thus the usual unit comparison applies. Rubin's main conjecture and cyclotomic control imply exact characteristic-zero vanishing in degrees zero through three from the four independent Mordell–Weil points. The unit coefficient at degree four then isolates the entire characteristic ideal. The same argument as at \(13\) gives trivial \(29\)-primary Tate–Shafarevich groups at the base and every rational cyclotomic layer. Over \(K=\mathbb Q(i)\) the two idempotents for quadratic base change give the same vanishing, since the twist by \(-1\) is isomorphic to \(E\) and \(29\ne2\). [Main conjecture and control at \(13\)](congruent-cyclotomic-jet-57715.md#selmer-consequences-over-every-cyclotomic-layer) · [Period comparison](https://arxiv.org/html/2609.08431v1#S3.SS2)

## The two-variable height determinant

Normalize the cyclotomic and anticyclotomic coordinates \(u,v\) by the sum and difference of the two ordinary reciprocity logarithms, as in the calculation at \(13\). The cyclotomic matrix \(H\) and the anticyclotomic cross matrix \(J\), divided by \(29\) and reduced modulo \(29\), are
\[
H=\begin{pmatrix}25&17&2&11\\17&6&9&22\\2&9&5&14\\11&22&14&23\end{pmatrix},\qquad
J=\begin{pmatrix}0&10&10&23\\19&0&1&17\\19&28&0&17\\6&12&12&0\end{pmatrix}.
\]
The selected square root of \(-1\) reduces to \(12\), with inverse \(17\). The height determinant is
\[
\det(uH+17vJ)=20u^4+10u^2v^2+7v^4
=20(u^2-7^2v^2)(u^2-9^2v^2).
\]
The four projective roots are \([7:1],[-7:1],[9:1],[-9:1]\). The cyclotomic leading coefficient from these heights is \(16\cdot32\cdot20\equiv3\pmod{29}\), agreeing with the independent symbol calculation. Lean checks the determinant, projective roots and normalization on the computed residues. [Height implementation](../congruent_heights_57715.py) · [Lean arithmetic](../CongruentHeights57715.lean) · [Logarithmic coordinates and CM height comparison](congruent-height-pencil-57715.md#all-directions-of-the-katz-function-and-fixed-weight-twists)

## Four scalar branches of the Selmer presentation

Let \(X\) denote the dual Selmer module of one CM line over the full \(\mathbb Z_{29}^2\)-extension of \(K\). The exact control argument at \(13\) applies with the same tame ramification and the nonanomalous unramified Frobenius \(-10\bmod29\). The cyclotomic calculation gives \(X/SX=\mathbb Z_{29}^4\), with trivial cyclotomic action. The absence of pseudo-null submodules and the nonzero cyclotomic characteristic series then give \(X[S]=0\). Thus \(X\) is free of rank four over \(B=\mathbb Z_{29}[[S]]\) and the cyclotomic variable \(T\) acts by a matrix \(SD(S)\). These variables use the same tangent normalization as the height determinant. [Exact control and the matrix presentation](congruent-mixed-sha-57715.md#exact-control-of-the-cm-selmer-groups) · [Agboola–Howard, Proposition 2.4.9](https://aif.centre-mersenne.org/item/10.5802/aif.2206.pdf#page=30)

The monic initial determinant is the characteristic polynomial of \(D(0)\) modulo \(29\). Perrin-Riou's leading-term formula identifies it with the monic height determinant because the cyclotomic term is a unit and the base \(29\)-primary Tate–Shafarevich group vanishes. Its four simple roots lift by Hensel's lemma to eigenvalues \(d_i(S)\in B\) of \(D(S)\). Their pairwise differences are units. The spectral projectors obtained by Lagrange interpolation split \(X\) into four direct summands over \(B\). Each summand is free of rank one, by reduction of the projectors modulo \((29,S)\) and local freeness. On the \(i\)-th summand, \(T\) acts by \(S d_i(S)\). The other CM line is obtained by conjugation, which inverts the anticyclotomic coordinate and permutes the same four slope residues. [Perrin-Riou, Theorem V.17](https://www.numdam.org/article/MSMF_1984_2_17__1_0.pdf#page=118)

For a primitive direction \((a,b)\in\mathbb Z_{29}^2\), specialize \(T=(1+t)^a-1\), \(S=(1+t)^b-1\). After division by \(t\) the specialization of the presentation is invertible whenever \([a:b]\) belongs to the 26 nonexceptional residue classes. Exact control then gives Mordell–Weil rank eight and trivial \(29\)-primary Tate–Shafarevich group over every finite layer of each such extension of \(K\). At a character of order \(29^n\) with one of these residual directions the Katz value has valuation \(4/\varphi(29^n)\) and the corresponding complex Hecke central value is nonzero by interpolation. In characteristic zero the homogeneous term vanishes precisely at the four slopes \(a/b=d_i(0)\). Only at these exact slopes can the order at the trivial character exceed four. A slope with exceptional reduction can still have order four and a nonunit leading coefficient.

## Exact reduction for the exceptional directions

Let \(p=29\), and suppose \(b\) is a unit and \(c=a/b\) lies in the residue class of \(d_i(0)\) for a single \(i\). Put
\[
u_c(S)=\frac{(1+S)^c-1}{S},\qquad h_n(S)=\frac{(1+S)^{p^n}-1}{S}.
\]
On the \(i\)-th summand the finite layer imposes the two relations \(S h_n\) and \(S(u_c-d_i)\). The augmentation splits off one copy of \(\mathbb Z_p\), and multiplication by \(S\) identifies the quotient of the augmentation ideal with \(B/(h_n,u_c-d_i)\). The other three summands impose \(S=0\). Hence the full dual on this CM line at layer \(n\) is
\[
\mathbb Z_p^4\oplus B/(h_n,u_c-d_i).
\]
The second term modulo \(p\) has dimension \(\min\{p^n-1,\operatorname{ord}_S(\overline{u_c}-\overline{d_i})\}\), with infinite order allowed. Applying this to both CM lines shows that the \(p\)-torsion Selmer dimension in each of the four exceptional degree-\(p\) extensions is at least ten, compared with eight over \(K\). The curve has no \(p\)-torsion in the tower, so the dimension can also be read in the usual finite \(p\)-Selmer group. The extra term could a priori contribute to rank or to Tate–Shafarevich groups.

Reduction of \(u_c\) through degree \(p-2\) depends only on \(c\bmod p\). More precisely, for \(c\ne c'\) the first nonzero coefficient of \(\overline{u_c-u_{c'}}\) has degree \(p^{v_p(c-c')}-1\), by Frobenius and the first digit at which the exponents differ. If the first mismatch with \(\overline{d_i}\) has degree \(k<p-1\) then \(k\geq1\) and is common to the entire residual class. In this case the extra summand is \((\mathbb Z/p^n)^k\) at every depth \(n\). Indeed \(R=B/(u_c-d_i)\) is free of rank \(k\) over \(\mathbb Z_p\) by Weierstrass preparation and \(S^k\in pR\). In \(\Phi_p(1+S)/p\) the only coefficient whose integrality requires this relation is \(S^{p-1}/p\), which belongs to \(SR\) because \(k<p-1\). Thus \(\Phi_p(1+S)/p\) is a unit in \(R\). Also \((1+S)^p-1\in pR\). Inductively, writing \(y=(1+S)^{p^{j-1}}-1\in pR\), the quotient \(\Phi_p(1+y)/p\) is a unit for every \(j\ge2\). Their product gives \(h_n=p^n\) times a unit. Finiteness then forces rank four on this CM line, and the extra summand gives the elementary divisors of its \(p\)-primary Tate–Shafarevich group. At finite-order characters in this class the corresponding Katz valuation is \((4+k)/\varphi(p^n)\) because the first unit term dominates the terms of larger degree and every term divisible by \(p\). The quartic height determinant gives the residue of \(d_i(0)\), so a higher Katz coefficient is needed to determine \(k\).

In particular, write \(F_4,F_5\) for the homogeneous pieces of degrees four and five of the reduction of a Katz generator in the multiplicative coordinates. At an exceptional residue \(r\), the coefficient of \(S^5\) after specialization is
\[
F_5(r,1)+\binom r2\partial_TF_4(r,1).
\]
Its nonvanishing is equivalent to \(k=1\). This criterion is independent of the unit ambiguity in the generator because \(F_4(r,1)=0\). Equivalently, a single finite-order twist of order \(29\) per residual class suffices to certify \(k=1\) if the normalized Katz value has valuation \(5/28\). More generally if the valuation is less than \(1+4/28\), it yields \(k=28v_{29}(F)-4\). In that range the term of degree \(k\) in \(u_c-d_i\) is the unique term of least valuation. If \(k\geq28\), all terms in that branch have valuation at least one after removing the common \(S^4\) factor of the specialization.

There is also an exact criterion for infinitely many finite-order zeros on a branch. Such zeros occur if and only if \(1+S d_i(S)=(1+S)^c\) identically for some \(c\in\mathbb Z_p\). For the forward implication, at any nontrivial torsion pair on a graph \(T=S d_i(S)\) the order of \(1+T\) is at most the order of \(1+S\), since \(v_p(T)\geq v_p(S)\). Thus for some exponent \(c_n\bmod p^n\) at level \(n\), \(u_{c_n}-d_i\) is divisible by the Eisenstein polynomial \(\Phi_{p^n}(1+S)\). In particular its reduction has order at least \(\varphi(p^n)\). The first-disagreement formula forces the exponents at any two such levels to coincide modulo \(p\) to the smaller level's depth. Infinitely many zeros give unbounded levels and a limiting exponent \(c\) agreeing with all these residues. The same zeros then lie on \(u_c-d_i\). A nonzero series in \(B\) has only finitely many zeros with \(v_p(S)>0\), by factoring out its power of \(p\) and applying Weierstrass preparation. This proves the identity. Conversely a binomial branch contains torsion pairs of arbitrarily large order. This criterion concerns mixed finite-order twists of this curve. Its untwisted complex second derivative remains undetermined.
