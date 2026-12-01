# The cyclotomic Kato direction and the genus Heegner trace line

Let \(E:y^2=x^3-57715^2x\), \(p=13\), and \(L=E(\mathbb Q)\otimes\mathbb Z_p\). The primitive cyclotomic Kato derivative and the primitive anticyclotomic Heegner derivative for \(F=\mathbb Q(\sqrt{-2135455})\) span different lines in \(L\). Their sum has index at most 13 in its saturation. These conclusions are detectable with two digits of previously computed heights. They give a bound on the intersection of the two systems' finite-layer trace images. [Cyclotomic Kato derivative](congruent-third-kato-derivative-57715.md) · [Genus Heegner trace lattice](congruent-heegner-base-norm-torus-57715.md)

## The second digit separates the two directions

Use the saturated basis \((P_j)\) of \(L\). Let \(H\) be the normalized cyclotomic height matrix and \(\ell\) the column of formal logarithms divided by \(p\). The cyclotomic Kato derivative generates the primitive line \(\mathscr K=\mathbb Z_p k\) with \(k=H^{-1}\ell\), up to a unit. This is the higher-rank Rubin formula applied to the genuine Kato class and its nonzero quartic. Let \(\mathscr Z=\mathbb Z_p z_0\) be the primitive genus Heegner line obtained by dividing the norm-compatible class by \((\gamma_{\rm ac}-1)^3\) and specializing. The first anticyclotomic height pairing with the transported companion point kills \(\mathscr Z\), either by the Bockstein description or by the trace height congruence at every layer. Write \(v_1\) for this height row, and \(v_2,v_3,v_4\) for the other three auxiliary height rows in their earlier order. [Rubin formula in rank four](congruent-third-kato-derivative-57715.md#the-exact-first-nonzero-cyclotomic-derivative) · [Four height rows and the trace congruence](congruent-heegner-trace-intersection-57715.md)

The exact linear arithmetic is
\[
k\equiv(53,71,25,164)^{\mathsf T}\pmod {169},
\qquad (v_i k)_{i=1}^4\equiv(39,61,1,126)^{\mathsf T}\pmod {169}.
\]
In particular \(v_1 k\) has valuation one, whereas \(v_1 z_0=0\). This separates the two characteristic-zero lines even though the first height congruence does not separate their reductions modulo 13. The other three fields exclude a primitive multiple of \(k\) from their first trace images already modulo 13. Lean checks \(Hk=\ell\) and every product in the displayed residues. [Lean second digit](../CongruentHeights57715.lean)

More precisely, since \(z_0\) is primitive, \(L/\mathscr Z\) is free. Define \(m\) by requiring the image of \(k\) in this quotient to be divisible by \(p^m\) and by no higher power. The calculation of \(v_1 k\) gives \(m=0\) or \(1\), since \(v_1\) factors through that quotient. In a basis beginning with \(z_0\), this says the three remaining coordinates of \(k\) generate the ideal \((p^m)\). It gives the saturation statement and, for every \(r\),
\[
\mathscr K\cap(\mathscr Z+p^rL)=p^{\max(0,r-m)}\mathscr K.
\]
The first-layer receipt determines \(\rho_{103}(z_0)=8\bmod13\) for the discrete logarithm in the normalization chosen there. The row of \(\rho_{103}\) is \((1,9,5,2)\) and \(\rho_{103}(k)=1\bmod13\). Thus the two cases are distinguished by the single assertion \(z_0\equiv(8,9,5,12)^{\mathsf T}\bmod13\): it holds exactly when \(m=1\). The present receipt alone leaves that first-layer assertion undetermined. [Reduction arithmetic](../heegner_finite_layer_57715.py) · [Cubic receipt and normalization](congruent-heegner-genus-full-57715.md#transfer-to-e_d-and-exact-order)

## Intersection of the actual cohomological trace images

Let \(\mathbb Q_r\) be the degree-\(p^r\) layer of the cyclotomic extension of \(\mathbb Q\), and take the global cohomology complex unramified outside \(S\), with \(S\) containing \(p\), infinity, and the bad primes. Write \(U=\gamma_{\rm cyc}-1\). Its Iwasawa \(H^1\) is free of rank one and specializes to \(\mathscr K\), and its \(H^2\) is \((\Lambda/(U))^3\), as established by the surjective cyclotomic Bockstein. Since \((\Lambda/(U))^3\) has projective dimension one, the truncation triangle splits in the derived category. The complex is represented by a differential \(\operatorname{diag}(0,U,U,U)\) from degree one to degree two. [Cyclotomic cohomology calculation](congruent-third-kato-derivative-57715.md#the-integral-cohomology-of-the-cyclotomic-tower)

In the finite group ring at level \(r\), the kernel of multiplication by \(U\) is the norm line. Augmentation carries its generator to \(p^r\). Derived specialization and Shapiro therefore identify the base trace image of \(H^1(\mathcal O_{\mathbb Q_r,S},T_pE)\) with \(\mathscr K+p^r L\). The upper cyclotomic group here carries the global cohomology conditions with relaxed localization at \(p\). The established anticyclotomic genus trace image on the plus summand is \(\mathscr Z+p^r L\). Taking their intersection gives
\[
(\mathscr K+p^rL)\cap(\mathscr Z+p^rL)
=p^rL+p^{\max(0,r-m)}\mathscr K.
\]
For \(r\ge2\) this differs from \(p^r L\) by a quotient of order at most 13. In particular no primitive class occurs as both kinds of trace at any such layer. A comparison using a common primitive trace class would fail even if the two first-layer directions agree.

## Remaining tests on the Heegner specialization

The two one-place CM height-dual vectors and the reflected anticyclotomic norm vector reduce to \((5,0,7,12)\), \((10,8,0,12)\), and \((11,4,4,1)\). The matrix with these three rows after \(k\bmod13\) has determinant \(2\bmod13\), checked in Lean. The three CM vectors span the kernel of the divided logarithm modulo 13. This is a residue statement: each one-place dual has nonzero divided logarithm of valuation one over \(\mathbb Q_{13}\). [CM norm vector](congruent-anticyclotomic-norm-57715.md#the-integral-anticyclotomic-complex-and-its-norm-direction) · [One-place duals](congruent-third-kato-derivative-57715.md#comparison-with-the-one-place-duals)

The genus height row and the detector at 103 leave an affine plane of possibilities for \(z_0\bmod13\). If its divided logarithm vanishes, the remaining possibilities form the affine line
\[
z(t)=(4+11t,7+11t,9+t,t)^{\mathsf T},\qquad t\in\mathbb F_{13}.
\]
On that line the cyclotomic self-height is \(6(t-6)(t-10)\). Thus both simpler tests vanish modulo 13 only at the two residues \((5,8,2,6)\) and \((10,0,6,10)\).

## A sharper residue test in the companion-21 field

Use the field \(\mathbb Q(\sqrt{-24735})\) and its height row \(v_3\). The strict two-dimensional lattice \(\ker v_3\cap\ker\ell\) has a basis reducing to \((76,40,1,0),(78,140,0,1)\) modulo 169. Solving the first two coordinates from the two linear equations gives this basis since the corresponding minor is a unit. In it the cyclotomic matrix is
\[
\begin{pmatrix}5&106\\106&88\end{pmatrix}\pmod {169},
\qquad \det=20\pmod{169}.
\]
Its negative determinant reduces to the nonsquare 6, so the form is anisotropic already modulo 13. In particular, for every \(x\in\ker v_3\), the divided logarithm and the cyclotomic self-height determine its exact divisibility in \(L\):
\[
\max\{a:x\in p^aL\}=\min\bigl(v_p(\ell(x)),\tfrac12 v_p(H(x,x))\bigr).
\]
Both sides are infinite for \(x=0\). For a nonzero \(x\), divide out its largest common power of \(p\). If the resulting primitive class has divisible logarithm, it lies in the strict kernel modulo 13 and has unit self-height. Otherwise its logarithm is a unit. This calculation gives two tests for a primitive cubic norm specialization in this field, using only its formal logarithm and self-height. The cubic specialization itself has yet to be evaluated in the companion-21 branch. [Height row and tame branch](congruent-heegner-trace-intersection-57715.md) · [Lean residue form](../CongruentHeights57715.lean)

## Finite-field reductions that determine the full residue

For a reduction prime \(l\), use the row \(\rho_l\) defined by multiplication by \((l+1)/13\) on \(E(\mathbb F_l)\), then discrete logarithm relative to the projected \(P_1\). The following triples of rows, with the first height row of the field, form invertible matrices modulo 13.

| Companion parameter | Reduction primes | Determinant modulo 13 |
|---:|---|---:|
| 37 | \(103,467,883\) | \(8\) |
| 5 | \(103,467,883\) | \(7\) |
| 21 | \(103,1039,2131\) | \(3\) |

The exact reduction script verifies the necessary splitting conditions at each prime and the matrix determinants. In particular each prime is inert in both the auxiliary field and \(\mathbb Q(i)\), has \(v_{13}(l+1)=1\), and has \(-57715\) square in \(\mathbb F_l^\times\), so the twisting map can be made over the rational reduction field. For the already primitive companion-37 class, the 103 reduction is known. The reductions at 467 and 883 would therefore determine its entire mod-13 class and decide whether \(m=0\) or \(m=1\). The predicted pair for \(m=1\) is \((1,7)\) in the same normalization. These are exact reduction tests on the rational basis. The corresponding weighted CM sums at the two additional primes remain to be computed. [Exact reduction replay](../heegner_finite_layer_57715.py)

The subsequent complete 883 reduction gives \(\rho_{883}(z_0)=\pm2\), so \(m=0\). The two trace images intersect exactly in \(13^rL\) at every layer. The complex identity \(L''(E,1)=0\) remains open. [Complete 883 calculation](congruent-heegner-second-detector-57715.md#complete-trace-and-its-consequence)
