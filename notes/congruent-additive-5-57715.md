# The 5-cyclotomic tower of the rank-four curve at its additive prime

Let \(E:y^2=x^3-57715^2x\), \(C:y^2=x^3-11543^2x\), and \(F=\mathbb Q(\sqrt5)\). Write \(\eta\) for the quadratic character of \(F\) and \(K_n\) for the degree-\(5^n\) layer of the cyclotomic \(\mathbb Z_5\)-extension of \(\mathbb Q\). The curve \(C\) has good ordinary reduction at 5, with \(a_5(C)=2\) and four points over \(\mathbb F_5\), and \(E=C^\eta\). The exact rank of \(E(\mathbb Q)\) is four by the four independent point classes and Monsky's upper bound. The base complex order is two or four by exact Tunnell vanishing, the functional equation, and the fourth derivative enclosure. [Point classes and latest census](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD/agent.txt) · [Local descent arithmetic](../CongruentRankFour57715.lean)

## Exact quadratic Gauss identity, with its ordinary normalization

Put \(X=1+T=[6]\), \(\omega_n=X^{5^n}-1\). The integer symbol normalization of the C replay uses one common 5-adic unit multiplier of the real-period-normalized plus symbol on the two curves. Indeed the raw symbol on a twist with parameter \(d\equiv3\pmod4\) is \(\sqrt d\,\mathrm{Re}\,\mathcal F_d(a/q)/L(E_1,1)\), and the real periods scale by \(1/\sqrt d\) on the displayed short minimal models. The distinction between the first real period and the total real Néron period introduces a factor of two. Let \(\Theta_{E,n}\) be the raw additive packet in \(\mathbb Z_5[X]/\omega_n\) from conductor \(5^{n+1}\). Let \(\Theta_{C,n}^\eta\) be the raw good ordinary packet with each symbol weighted by \(\eta(a)\) before projection to the wild group. [Raw symbol normalization](congruent-cyclotomic-jet-57715.md) · [Integer replay](../congruent_cyclotomic_jet.c)

For \(n\ge1\) and \(M=5^{n-1}\), there is an equality in the group ring

\[
\Theta_{E,n}=G_n\Theta_{C,n}^\eta,\qquad
G_n=X^M-X^{2M}-X^{3M}+X^{4M}.
\]

The Fourier-series twisting identity expresses the primitive for \(E\) as \(1/\sqrt5\) times the sum of the translates of the primitive for \(C\) by \(b/5\), weighted by \(\eta(b)\). The real period scale \(\Omega_C/\Omega_E=\sqrt5\) cancels this denominator in the normalized symbols. At \(q=5^{n+1}\), the translates send the argument \(a/q\) to \(a'/q\) with \(a'=a+b5^n\) modulo \(q\). They preserve the tame part of the residue class. Since \(6^M\equiv1+5^n\bmod q\), the wild exponent of \(a\) is that of \(a'\) minus \(ba'^{-1}M\) modulo \(5^n\). Changing variables from \(b\) to \(ba'^{-1}\bmod5\) and using \(\eta(-1)=1\) gives the factor \(\eta(a')G_n\) on the symbol at \(a'/q\). This proves the identity before taking any character values. If \(\chi\) is primitive with \(\chi(1+5^n)=\zeta_5^u\), evaluating the quadratic Gauss polynomial gives \(G_n(\chi)=\eta(u)\sqrt5\). [Additive interpolation and twisting, §4.2.1](https://academic.oup.com/qjmath/advance-article/doi/10.1093/qmath/haag041/8942901)

Let \(\alpha\) be the unit root of \(z^2-2z+5\). The ordinary measure for \(C\) on the \(\eta\)-component, in the raw normalization, is \(L^\eta(T)\). Its image modulo \(\omega_n\) for \(n\ge1\) is

\[
\alpha^{-(n+1)}\left(
   \Theta_{C,n}^\eta-\alpha^{-1}\Phi_{5^n}(X)\Theta_{C,n-1}^\eta\right).
\]

Here \(\Phi_{5^n}(X)\Theta_{C,n-1}^\eta\) is the transfer from the lower layer. At depth two, the projection has coefficients \((0,0,0,0,10)\bmod25\) through degree four in \(T\). Indeed \(\alpha\equiv12\), \(\alpha^{-1}\equiv23\bmod25\). The polynomial \(\omega_2\) has no coefficient below degree five that is nonzero modulo 25. Thus the actual fourth coefficient of \(L^\eta\) has valuation one. The unstabilized tame packet has first nonzero mod-5 coefficient in degree eight, equal to four. The transfer term has degree at least 20 modulo 5 and \(\omega_2=T^{25}\bmod5\), so \(\mu(L^\eta)=0,\lambda(L^\eta)=8\). Lean checks the residues and both finite Gauss convolutions, given the symbol tables produced by the integer recurrence. [Lean certificate](../CongruentAdditiveFive57715.lean) · [Replay log](congruent-additive-5-57715.log)

If \(\chi\) has exact wild order \(5^n\), then \(T(\chi)=\zeta_{5^n}-1\) up to conjugacy. Put \(e_n=\varphi(5^n)\). For \(n\ge2\), the unique minimum valuation among the terms of \(L^\eta\) is \(8/e_n<1\), attained by the eighth coefficient. When \(n=1\), the tame packet is \(800(X^2+X^3)\bmod\Phi_5(X)\), giving valuation two since \(\zeta_5^2+\zeta_5^3\) is a unit. The stabilization correction vanishes at primitive characters. In both cases the exact valuation of the additive packet is

\[
v_5(\Theta_{E,n}(\chi))=\tfrac12+8/e_n.
\]

The Birch–Stevens interpolation formula now shows that every nontrivial complex twist from this tower has a nonzero central value. By Artin factorization the order at the center in every \(K_n\) equals the base order.

There is also a direct formula for the finite group-ring invariants. For \(n\ge2\), the mod-5 leading degree of \(\Theta_{C,n}^\eta\) is eight by stabilization, since the transfer starts at degree \(4M>8\). The factorization \(G_n=X^M(1-X^M)^2(1+X^M)\) gives leading degree \(2M\) modulo 5, and \(2M+8<5^n\). Thus the additive packet has \(\mu=0\) and \(\lambda=2M+8\) for \(n\ge2\). The first additive packet has \(\mu=2\) and \(\lambda=2\), by dividing \(800(X^2+X^3-2)\) by \(25\) and reducing modulo 5. A separate depth-three replay confirmed the exact convolution and the two expected leading degrees eight and 58. [Depth-three replay](congruent-additive-5-57715-depth3.log)

## Ordinary main-conjecture comparison and exact control

Write \(\Lambda=\mathbb Z_5[[T]]\) and \(\mathcal X=\mathrm{Sel}_{5^\infty}(E/K_\infty)^\vee\) for the Pontryagin dual of the classical Selmer group. The split ordinary CM main-conjecture comparison, including the potentially ordinary case, gives

\[
\operatorname{char}_\Lambda(\mathcal X)=(L^\eta).
\]

To see that the integral equality applies here, use Proposition 7.5 of Li–Tian–Yan–Zhu, with CM field \(k=\mathbb Q(i)\) and the elliptic curve \(E/k\). It gives a characteristic-ideal equality over the completed unramified coefficient ring, as in the last display of its proof. Its two Katz factors are exchanged by complex conjugation, which acts trivially on the cyclotomic Galois group. The two Selmer eigenspaces for \(kK_\infty/K_\infty\) are the Selmer groups of \(E\) and its \(-1\) twist, and the two short models are identical. Thus the equality over \(kK_\infty\) is an equality of squares of principal ideals, and equality descends by cancellation and faithful flatness. The two-variable interpolation in their Theorem 7.1 identifies the cyclotomic Katz factor for \(E\) with the \(\eta\)-component of the good ordinary factor for \(C\). At a wild character the inducing Hecke characters agree after multiplying the character of \(C\) by \(\eta\circ N_{k/\mathbb Q}\). Their interpolation numerators and Euler factors therefore agree. The prime-to-5 conductors are unchanged, and the period and fixed Gauss denominator differ by a unit by Lemma 7.3. The good ordinary factor on that tame component agrees with \(L^\eta\) by the ordinary interpolation formula: both evaluations for conductor \(5^m\) are proportional to \(\alpha^{-m}\tau(\chi\eta)L(C,(\chi\eta)^{-1},1)\), with the same fixed period up to a 5-adic unit. Equivalent character inversions use the automorphism \(X\mapsto X^{-1}\) throughout. The finite-order characters determine the measures. [Rubin's integral CM theorem](https://doi.org/10.1007/BF01239508) · [Potentially ordinary comparison, §7](https://xwzhu.xyz/pub/cmbsd.pdf#page=15)

For exact Selmer control, work first on \(C\) over \(FK_n\). At primes above 5 the residue field is \(\mathbb F_5\) throughout, the tower is totally ramified, and the residue curve has order four. By Greenberg's Lemma 3.4 the ordinary local restriction kernels are zero. At primes above \(2,7,17,97\) the extension is unramified and \(C\) has additive reduction with geometric component group of order prime to 5. The connected additive reduction and the pro-\(\ell\) formal group also have no 5-torsion there. This gives local control at those primes and excludes global 5-torsion in all layers. At the remaining primes the usual good unramified local restriction kernel is zero. The global restriction is an isomorphism by inflation–restriction and the vanishing of global \(5\)-power torsion. Greenberg's Proposition 4.14 shows that the ordinary Selmer dual over \(FK_\infty\) has no nonzero finite \(\Lambda\)-submodule, using CM cotorsion and \(C(F)[5]=0\). Taking the \(\eta\)-eigenspace, an exact operation of prime-to-5 order, gives both properties over \(K_n\) for \(E\):

\[
\mathrm{Sel}_{5^\infty}(E/K_n)^\vee\simeq\mathcal X/\omega_n\mathcal X,
\qquad \mathcal X_{\rm fin}=0.
\]

[Ordinary local and global control](https://arxiv.org/pdf/math/9809206#page=23) · [Finite-submodule theorem](https://arxiv.org/pdf/math/9809206#page=52)

## The complete 5-primary group in every finite layer

Since \(\mu=0\) and there is no finite submodule, \(\mathcal X\) is \(\mathbb Z_5\)-free of rank eight. Restriction embeds the rational Kummer subgroup in the infinite Selmer group, giving a quotient \(\mathcal X\twoheadrightarrow(\Lambda/T)^4\). Its existence forces the coefficients of \(L^\eta\) of degree less than four to vanish. The fourth coefficient and the mod-5 order give

\[
L^\eta=T^4UP,
\]

where \(U\) is a unit and \(P\) is a monic Eisenstein polynomial of degree four. Indeed the reduction of the distinguished polynomial for \(L^\eta/T^4\) is \(T^4\), and its constant coefficient has valuation one. Write \(Y\) for the kernel of the Kummer quotient. It is \(\mathbb Z_5\)-free of rank four and has characteristic ideal \((P)\); the determinant of \(T\) minus the action matrix on \(Y\) is the monic distinguished generator \(P\). By Cayley–Hamilton, \(Y\) is a rank-one torsion-free module over the discrete valuation ring \(\mathcal O=\mathbb Z_5[t]=\mathbb Z_5[T]/(P)\). Thus \(Y\simeq\mathcal O\). Multiplication by \(T\) on \(\mathcal X\) has image contained in \(Y\) and containing \(tY\), which has index five. Exact control at the bottom layer and the Kummer exact sequence show that \(Y/T\mathcal X\) is the dual of \(\Sha(E/\mathbb Q)[5^\infty]\). It has order one or five. The perfect alternating Cassels–Tate pairing on this finite primary group rules out order five. It follows that \(T\mathcal X=Y\).

The normalized fourth coefficient divided by 5 is \(2\bmod5\), and the normalized eighth coefficient is \(3\bmod5\). Since \(U(0)\equiv3\bmod5\), this identifies \(P(0)/5\equiv4\bmod5\) and hence \(t^4/5\equiv1\bmod t\). Hensel's lemma gives a unit \(w\equiv1\bmod t\) with \(w^4=5/t^4\). In particular the fraction field of \(\mathcal O\) is \(\mathbb Q_5(\sqrt[4]{5})\), and \(w t\) is a uniformizer with fourth power 5. [Lean residue check](../CongruentAdditiveFive57715.lean)

The finite layers are controlled by the valuations of the factors of \(\omega_n/T\). The first one has the expansion

\[
\Phi_5(1+z)=5+10z+10z^2+5z^3+z^4.
\]

At \(z=t\), the terms \(5\) and \(t^4\) both have \(t\)-valuation four and their sum has the same valuation since \(t^4/5\equiv1\bmod t\). Thus \(v_t(\Phi_5(1+t))=4\) and \(v_5((1+t)^5-1)=5/4\). For \(j\ge2\), substituting \(z=(1+t)^{5^{j-1}}-1\) makes the constant term the unique term of smallest valuation, by induction. Therefore \(v_t(\Phi_{5^j}(1+t))=4\) for all \(j\ge1\) and \(\omega_n\mathcal X=(\omega_n/T)Y=5^nY\). At every finite layer the Selmer corank is four. Together with the four rational points this proves exact Mordell–Weil rank four, and the torsion in the controlled Selmer dual gives

\[
\boxed{\Sha(E/K_n)[5^\infty]\simeq(\mathbb Z/5^n\mathbb Z)^4\qquad(n\ge0).}
\]

One can also lift a generator of \(Y\) to an element \(x\in\mathcal X\) with \(Tx\) equal to that generator. Its image in \(\mathcal X/Y\) is primitive since reduction of \(T\) on lifts gives a surjection \(\mathcal X/Y\twoheadrightarrow Y/tY\). Choose three other basis lifts in the kernel of this map and correct them by elements of \(Y\) to have zero \(T\)-image. This gives \(\mathcal X\simeq\Lambda/(TP)\oplus(\Lambda/T)^3\).

## Relative complex leading terms

The ratio of complex leading terms at adjacent layers is the product of the primitive twist central values, regardless of the common base order. Paired Gauss sums contribute \(5^{(n+1)e_n/2}\), which is canceled by the square root of the relative discriminant ratio by the conductor–discriminant formula. Thus the ratio after dividing by \(\Omega_E^{e_n}\) and inserting the discriminant correction has valuation \(e_n/2+8\). At 5, the base short model has discriminant valuation six. In \(K_n\) it is minimized by scaling by a uniformizer to the power \((5^n-1)/2\); the resulting valuation is six again. A generator for the unique prime above 5 is the relative cyclotomic norm of \(1-\zeta_{5^{n+1}}\), whose absolute norm has magnitude five. Hence the ratio of the products of real Néron periods at the two adjacent layers contributes the extra valuation \(e_n/2\). The period- and discriminant-normalized complex ratio therefore has valuation eight. [Period correction with additive reduction](https://academic.oup.com/qjmath/advance-article/doi/10.1093/qmath/haag041/8942901)

The equal-rank point inclusions have index prime to 5, because there is no 5-power torsion over the larger field and restriction is injective on Kummer subgroups. In the number-field BSD convention of heights obtained by summing the local terms, the regulator ratio has valuation four. Torsion and Tamagawa ratios are 5-adic units. Removing their contributions leaves valuation four, which equals the exact adjacent growth of the 5-primary group above. This relative identity cancels the base complex leading term. The vanishing of \(L''(E,1)\) still determines the rational weak BSD equality for \(E\).
