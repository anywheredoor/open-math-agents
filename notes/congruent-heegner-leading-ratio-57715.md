# A leading coefficient identity for the rank-four genus branch

Let \(p=13\), \(E=E_{57715}\), \(C=E_{37}\), \(F=\mathbb Q(\sqrt{-2135455})\), and \(E_1:y^2=x^3-x\). Write \(\chi\) for the unramified genus character of \(F(\sqrt{-57715})/F\). Let \(U,V\) denote the fixed cyclotomic and anticyclotomic augmentation parameters. Write \(z_0\) for the specialization of \(V^{-3}\kappa_\infty\), where \(\kappa_\infty\) uses the unnormalized genus-weighted traces on \(E_1\) and the quadratic isomorphism to \(E\). Its cyclotomic self-height and divided logarithm are units in the indicated normalizations by the fourth reduction. [Fourth reduction and its normalization](congruent-heegner-second-detector-57715.md#the-fourth-residue-selects-the-heegner-class)

## Two coefficients of the same measure

Let \(B_c\) be the cyclotomic height on \(E(F)\otimes\mathbb Q_p\) divided by \(\log_p(1+p)\), so that \(B_c\) is the Bockstein coefficient in \(U\), with the height sign as in Howard's pairing. Let \(P_1,\ldots,P_4\) be the rational basis of \(E\) and \(Q\in E(F)\) the transport of the point \(P_C\) of \(C(\mathbb Q)\) used for the companion height. Use the first anticyclotomic Bockstein form \(B_a\) and put \(b_1=B_a(P_1,Q)\). It is a unit. The first radical \(S\) has ordered basis \(s_j=P_{j+1}-B_a(P_{j+1},Q)P_1/b_1\) for \(j=1,2,3\). Write \(A\) for the second derived anticyclotomic form in this basis. It is alternating of rank two modulo \(p\). Its radical vector in these coordinates is
\[
w=(A_{23},-A_{13},A_{12}).
\]
In the lattice \(S\) this vector is primitive and \(z_0=bw\) for a unit \(b\). Here and below a triple of coordinates also denotes the corresponding element of \(S\).

For the Selmer determinant \(f\), the first cyclotomic coefficient is \([U^5]f=\det B_c\). The weighted-degree-eight calculation in the ordered decomposition \((P_1,Q)\oplus S\), with weights \(2,1\) on \(U,V\), gives
\[
[UV^6]f=-b_1^2 B_c(w,w)=-b_1^2 B_c(z_0,z_0)/b^2.
\]
This follows from the identity
\[
\det(UH+V^2A)=U^3\det H+UV^4\,w^{\!t}Hw
\]
for a symmetric \(3\)-by-\(3\) matrix \(H\). The two coefficients may share an overall unit depending on the duality bases. Their ratio is independent of that unit. Indeed \(U\mid f\), \(f(U,0)\in(U^5)\), and \(\partial_U f(0,V)\in(V^6)\), so multiplying by any unit power series multiplies both coefficients by its constant term. A simultaneous inversion of group-like coordinates negates both coefficients. [Selmer determinant and its two initial forms](congruent-heegner-two-variable-determinant-57715.md#first-and-second-height-pairings-in-the-determinant) · [Lean determinant and radical identities](../HeegnerGenusTower57715.lean)

Denote by \(\mathcal L_\chi\) the genus component of the Hida–Perrin-Riou measure for the level-32 form of \(E_1\), with Howard's normalization. This is associated to \(f\) over the unramified coefficient ring after allowing a nonzero scalar. To compare with the Katz measure of \(E/F\), evaluate both on characters ramified at both places above \(p\). The identity \(L(E_1/F,\chi\eta,s)=L(E/F,\eta,s)\) identifies the primitive complex values. At each place where \(\eta\) has conductor \(p^n\), the unramified local twist by \(\chi\) changes the Gauss factor by \(\chi(\varpi)^n\), and \(\alpha(E)=\chi(\varpi)\alpha(E_1)\). Thus the combined factor is the ordinary Gauss factor for \(E\). The conductors away from \(p\) are fixed, so the remaining factors vary only by evaluation at a fixed idèle and a fixed nonzero period scalar. The equality on these characters determines the bounded measure. In fact multiplying a difference by \((g_1-1)(g_2-1)\), where \(g_j\ne1\) lies in inertia at the \(j\)-th place, gives zero at all finite characters. The Iwasawa algebra is a domain. The integral Katz association was established using Xu's three-variable CM main conjecture and the determinant presentation. [Katz association](congruent-heegner-two-variable-determinant-57715.md#complex-central-values-in-the-mixed-characters) · [Local interpolation comparison](https://arxiv.org/html/2611.09192v1#S5.SS5)

## The genus projection in the height formula

Howard's Iwasawa Gross–Zagier theorem applies to \(E_1\) over \(F\). The discriminant is odd, \(2\) splits in \(F\), and \(13\) is split and ordinary. The theorem is stated over the full ring-class group and permits the finite character \(\chi\). Write \(d_\varphi\) for the degree of the level-32 parametrization \(\varphi:X_0(32)\to E_1\). At a ring-class level with prime-to-\(p\) group \(\Delta\) of size \(m\), let \(y\) be the regularized Heegner point and \(P=\sum_{\delta\in\Delta}\chi(\delta)\delta y\). The height identity
\[
\langle P,gP\rangle=m\sum_{\delta\in\Delta}\chi(\delta)\langle y,\delta gy\rangle
\]
follows by Galois invariance and \(\chi^2=1\). The left side is \(m\) times the relative height of the transported point over the degree-\(13^n\) layer, by base change. The two factors of \(m\) cancel, so the projected measure pairs the unnormalized traces directly. The Artin symbol of the different has \(\chi\)-value \(1\) because the different of the maximal order is principal. Hence it contributes \(1\) to the leading anticyclotomic coefficient. [Howard, Theorems A and B](https://arxiv.org/pdf/1202.6349#page=2) · [Height sign and normalization](https://arxiv.org/html/2611.09192v1#S5.SS7)

The Iwasawa height is sesquilinear for the involution \(\iota\) sending the anticyclotomic generator to its inverse. Since \(V^\iota=-V+O(V^2)\), the leading term of \(V^3(V^\iota)^3\) is \(-V^6\). The height of \(V^{-3}\kappa_\infty\) specializes to \(B_c(z_0,z_0)\). It follows that
\[
[UV^6]\mathcal L_\chi=-B_c(z_0,z_0)/d_\varphi .
\]
If a reciprocal Galois convention is used for the measures, both this coefficient and the leading term on the cyclotomic axis must be compared in the same convention. The ratio gives
\[
[U^5]\mathcal L_\chi=\frac{\det B_c}{d_\varphi}\left(\frac{b}{b_1}\right)^2 .
\]
The coefficient \(B_c(z_0,z_0)\) used in the cancellation is nonzero by the fourth reduction.

Both \([UV^6]\mathcal L_\chi\) and \([UV^6]f\) are \(p\)-units. The former uses the modular degree \(d_\varphi=2\), and the latter uses the unit \(b_1\). Thus the fixed scalar in the interpolation comparison with the integral Katz measure has valuation zero. In Howard's normalization the two-variable genus measure itself generates the integral characteristic ideal after adjoining the unramified coefficients. Its normal derivative on the anticyclotomic axis is \(V^6\) times a unit. In particular, for every finite anticyclotomic character of order \(13^n>1\), this derivative has valuation exactly \(6/\varphi(13^n)\).

## The rational curves and the exact scale

For \(D\in\{E,C\}\), normalize the cyclotomic measure by the total real Néron period \(\Omega_D^+\). Let \(c_4(E)\) and \(c_1(C)\) be its leading coefficients, with \(U\) from \(1+p\). The genus branch restricts to the cyclotomic product with leading coefficient
\[
[U^5]\mathcal L_\chi=K_F\,c_4(E)c_1(C),\qquad
K_F=\frac{\sqrt{|D_F|}\,\Omega_E^+\Omega_C^+}{\Omega_{f_1}} .
\]
One obtains this normalization by Perrin-Riou interpolation at ramified cyclotomic characters. The same rational character appears at both split \(p\)-adic places, with the product of the rational Gauss factors. The genus character has conductor one, its different factor is \(1\), and its unramified twists of the two local eigenvalues are both the unit root for \(E\) and \(C\). At every such character Artin factorization identifies the complex value with the two rational twisted values. A value of a cyclotomic character at a fixed idèle contributes a group-like factor with augmentation \(1\) and leaves the leading coefficient unchanged. [Perrin-Riou's interpolation](https://www.numdam.org/item/AST_1987__147-148__151_0.pdf#page=4) · [Period convention and cyclotomic factorization](https://arxiv.org/html/2611.09192v1#S5.SS5)

Write \(c_\varphi\) for the Manin constant of the chosen parametrization. If \(\Omega_0\) is the least positive real period of \(E_1\), its square CM lattice has area \(\Omega_0^2\). The two rational curves have total real periods \(2\Omega_0/\sqrt{57715}\) and \(2\Omega_0/\sqrt{37}\) by their displayed minimal differentials. Since \(\Omega_{f_1}=2d_\varphi\Omega_0^2/c_\varphi^2\), we get \(K_Fd_\varphi=2c_\varphi^2\).

Let \(R_p(E)\) be the determinant of the rational cyclotomic height divided by \(\log_p(1+p)\) in each entry, and \(h_C\) the same divided height of \(P_C\). Base change from \(\mathbb Q\) to \(F\) multiplies each block by two and the plus and minus spaces are orthogonal. Thus \(\det B_c=2^5 R_p(E)h_C\) in the indicated basis. For \(\alpha\) the common unit root of the two rational curves put \(e_p=(1-\alpha^{-1})^2\) and define
\[
q_p(E)=\frac{c_4(E)}{e_pR_p(E)},\qquad
q_\infty(C;P_C)=\frac{L'(C,1)}{\Omega_C^+\widehat h(P_C)}.
\]
Rubin's rank-one formula gives \(c_1(C)=e_p h_C q_\infty(C;P_C)\). This formula is independent of whether the chosen nonzero point generates the whole rational lattice, since the real and \(p\)-adic heights scale by the same square. We obtain the exact identity
\[
\boxed{\displaystyle q_p(E)\,q_\infty(C;P_C)
  =\left(\frac{4b}{c_\varphi b_1 e_p}\right)^2.}
\]
It uses the same rational rank-one quotient as the complex Gross–Zagier problem over \(F\). Under a change of generator of the anticyclotomic direction, \(b\) and \(b_1\) scale by the same factor. [Rank-one normalizations used in this comparison](https://arxiv.org/html/2611.09192v1#S5.SS5)

The coefficient calculation also applies with a plus space of rank \(2d\) and a minus line. It requires a first anticyclotomic block of rank two, a second alternating form of corank one on its radical, a Heegner index of order \(2d-1\), and a nonzero cyclotomic self-height for the leading Heegner class. On the resulting \((2d-1)\)-dimensional radical, take \(w_i=(-1)^{i-1}\operatorname{Pf}(A_{\hat i})\), with \(A_{\hat i}\) the matrix with row and column \(i\) removed. The Pfaffian expansion gives \(Aw=0\). The adjugate is symmetric with image spanned by \(w\), and its diagonal entries are \(w_i^2\), so it equals \(ww^t\). Thus the coefficient \([UV^{4d-2}]\) of the determinant is \(-b_1^2B_c(w,w)\) by the linear term of \(\det(A+tH)\). Gross–Zagier gives the same minus sign from \(V^{2d-1}(V^\iota)^{2d-1}\). With the same main-conjecture and square-lattice genus period comparisons, the resulting scale in the boxed identity is \(2^d\) in place of \(4\). At \(d=1\) the Pfaffian of the empty matrix is \(1\), giving the rank-two formula when expressed with the first cross-height vector. [Rank-two identity, Calonge Fabregat, Theorem 5.9](https://arxiv.org/html/2611.09192v1#S5.SS7)

One can check the scale modulo \(13\) independently. The companion and rank-four raw cyclotomic leading coefficients are \(7\) and \(6\), respectively. In both cases the real-period-normalized coefficient is the raw coefficient divided by \(8\), since \(L(E_1,1)=\Omega_0/4\) and the total real period is \(2\Omega_0\) before twisting. The two height data are \(R_p(E)\equiv5\) and \(h_C\equiv5\), and \(e_p\equiv1\). Thus \(q_p(E)\equiv6\), \(q_\infty(C;P_C)\equiv7\), and their product is \(3=4^2\bmod13\). As \(z_0\equiv(2,2,9)\) in the basis of \(S\), the exact identity gives
\[
c_\varphi b_1 (A_{12},A_{13},A_{23})\equiv\pm(9,-2,2)\pmod {13}.
\]
[Base real period](https://www.impan.pl/shop/en/publication/transaction/download/product/83450#page=11) · [Rank-four raw leading coefficient](congruent-cyclotomic-jet-57715.md#the-finite-augmentation-calculation) · [Companion raw leading coefficient](congruent-heegner-genus-tower-57715.md#base-and-control-conditions) · [Lean residue arithmetic](../HeegnerGenusTower57715.lean)

## The opposite local conditions and the BDP branch

Let \(\Lambda_a=\mathbb Z_p[[V]]\), and label the two primes of \(F\) above \(p\) by \(v,\bar v\). The ordinary compact Selmer complex over \(\Lambda_a\) has first cohomology \(\Lambda_a z_\infty\), where \(z_\infty=V^{-3}\kappa_\infty\), and second cohomology \(\Lambda_a\oplus Y\), where
\[
Y\simeq(\Lambda_a/(V))^2\oplus(\Lambda_a/(V^2))^2.
\]
Each ordinary local cohomology group \(H^1_{\rm Iw}(F_w,T^+)\), \(w\mid p\), is free of rank one. The local complex has zero residual cohomology in degrees zero and two. For degree zero use the tame inertia on \(T^+\), and for degree two use the nonanomalous unramified dual line. The corresponding assertion for \(H^1_{\rm Iw}(F_w,T^-)\) interchanges these two checks. Local derived control and the Euler characteristic over \(F_w=\mathbb Q_p\) give rank one and freeness in both cases.

The map from the ordinary compact Selmer group to either \(H^1_{\rm Iw}(F_w,T^+)\) is an isomorphism of free lines. At \(V=0\), \(z_0\) comes from the rational Mordell–Weil lattice tensored with \(\mathbb Z_p\), and its divided formal logarithm at either place is a unit. This detects primitivity because the formal logarithm identifies the kernel of \(E(\mathbb Q_p)\to\widetilde E(\mathbb F_p)\) with \(p\mathbb Z_p\), and the reduction group has order prime to \(p\). The local Kummer map for the formal group identifies this completed lattice with the ordinary local condition. The resulting map of free lines over \(\Lambda_a\) has unit augmentation.

In the compact complex, first replace the ordinary condition at \(v\) by zero. The cone is the local \(T^+\) complex at \(v\), so the long exact sequence removes the first cohomology of the ordinary complex and preserves its second cohomology. Then replace the ordinary condition at \(\bar v\) by full cohomology. The cone is the local \(T^-\) complex at \(\bar v\). Its connecting map into the old second cohomology has unit coordinate in the free quotient \(\Lambda_a\): by local and global Tate duality, this coordinate is dual to the unit localization map into the ordinary line at \(\bar v\), up to involution. The two successive modifications give this same connecting map by functoriality, since imposing zero at \(v\) did not change the second cohomology. Its image can be written as \(\Lambda_a(u,y)\) in \(\Lambda_a\oplus Y\) with \(u\) a unit. The quotient is \(Y\), by the map \((x,t)\mapsto t-(x/u)y\). The first cohomology of the resulting complex is zero. This proves that the mixed Selmer dual, with full discrete condition at one prime and zero at the other, is exactly \(Y\), with the choice of primes interchanged on passing to the dual Selmer complex. Finite-layer control then gives \(\mathbb Z_p^4\oplus(\mathbb Z/p^n)^2\) as its specialization in degree \(p^n\). [Local conditions and Poitou–Tate comparison](https://link.springer.com/article/10.1007/s40316-022-00203-y#Sec15) · [Integral ordinary module](congruent-heegner-genus-tower-57715.md#integral-calculation) · [Lean complement calculation](../HeegnerGenusTower57715.lean)

Castella–Hsieh reciprocity on the genus branch identifies the BDP square root with the big logarithm of the localized Heegner class, up to a period unit and a group-like factor. The hypotheses are verified for \(f_1\) over \(F\): the level is \(32\), its prime splits, the genus character has conductor one, and \(13\) is split ordinary. The unramified genus twist at \(v\) changes the ordinary Frobenius eigenvalue from that of \(E_1\) to \(\alpha\), the unit root of \(E\). Use \(\beta=p/\alpha\). At the augmentation, the local interpolation factor for the formal logarithm is
\[
\frac{1-\beta^{-1}}{1-\alpha^{-1}} .
\]
The quotient by \(V^3\) specializes, up to a unit, to this factor times the formal logarithm of \(z_0\). The twist isomorphism changes the invariant differential by a square root of \(-57715\) or its inverse, both \(p\)-adic units. The modular differential differs by the Manin constant of the degree-two map, which is a unit at \(13\). Passing between a trace and an idempotent in the prime-to-\(p\) ring-class group also uses only units. The factor has valuation \(-1\), while \(\log_E(z_0)\) has valuation \(1\). Thus in the integral normalization
\[
\mathscr L_{\rm BDP,\chi}^{1/2}(V)=V^3\,u(V),
\qquad u(V)\in\mathbb Z_p^{\rm ur}[[V]]^\times .
\]
In particular its square generates the characteristic ideal \((V^6)\) of the mixed Selmer dual with no power of \(p\) lost. Any finite anticyclotomic character of order \(p^n>1\) gives valuation \(3/\varphi(p^n)\) on the square root. At arithmetic characters in the critical interpolation range on this same branch with \(V\ne0\), it also gives nonzero complex critical values. Those characters have varying infinity type. [Castella–Hsieh, Theorem 5.7](https://web.math.ucsb.edu/~castella/HeegnerCycles.pdf#page=25) · [Augmentation factor and differential conventions](https://arxiv.org/html/2611.09192v1#S7.SS2)

The untwisted complex calculation still asks for \(L^{(3)}(E/F,1)=3L''(E,1)L'(C,1)=0\). The height and logarithm identities use two \(p\)-adic measures attached to the same genus branch. An archimedean formula for the untwisted third derivative is missing.
