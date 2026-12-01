# Cyclotomic cohomology of the rank-four point motive

Let \(E=E_{57715}\), \(p=13\), and \(M=[\mathbb Z^4\to E]\), with the standard basis sent to the four rational generators \(P_j\). The previously computed finite Selmer groups of \(M\) vanish. After relaxing the condition at \(13\), the global cohomology in degree one is a single cyclotomic line. The ordinary height identifies its direction, and the punctured arithmetic surface with \(13\) inverted has a single relative \(13\)-primary Brauer line. [Point motive and punctured surface](congruent-point-motive-57715.md)

## Relaxed cohomology of the elliptic representation

Put \(B=\{2,3,5,7,17,23,29,73,97\}\), \(S=B\cup\{13\}\), and denote the Galois group with ramification allowed at \(S\) and infinity by \(G_S\). Write \(R_n=\mathbb Z/13^n\), \(A_n=E[13^n]\), \(C_n=R_n^4\) with trivial action, and \(M_n=M[13^n]\).

At the bad primes in \(B\), the additive reduction, prime-to-\(13\) component orders and pro-\(\ell\) identity groups give \(A_n(\mathbb Q_\ell)=0\). At the other primes in \(B\), the counts at \(3,23,29,73\) are \(4,24,40,68\), each prime to \(13\). Local Tate duality and the Euler characteristic formula then give vanishing in degrees zero, one and two at \(B\). At \(13\) the count is \(20\), so degrees zero and two vanish there. The local Kummer group \(F_n=E(\mathbb Q_{13})/13^nE(\mathbb Q_{13})\) identifies with \(R_n\) by the divided logarithm \(\log_E/13\) on the \(13\)-adic completion of the group of points.

In the rational basis its row \(\ell^{\mathsf T}\) has residues \((9,8,10,11)\). To compute them, multiply each \(P_j\) by \(20\), compute the formal parameter \(-x/y\), and divide by \(260\) before reducing modulo \(13\). The formal parameter and formal logarithm agree to the needed precision. The first residue is a unit, so localization is onto \(F_n\) for all \(n\). [Logarithm and height arithmetic](../CongruentHeights57715.lean#L108)

The ordinary Selmer group equals \(L_n=E(\mathbb Q)/13^nE(\mathbb Q)=R_n^4\) by the known vanishing of \(13\)-primary Sha. To see that relaxing at \(13\) adds no degree-one classes for \(A_n\), apply global reciprocity to their local pairing with ordinary classes. At \(13\) the ordinary classes fill the self-annihilating local Kummer group \(F_n\), and elsewhere the pairings are zero. The relaxed classes must therefore be Kummer at \(13\) too. Poitou–Tate duality, using \(H^2(\mathbb Q_\ell,A_n)=0\) at all \(\ell\in S\), then gives
\[
 H^1(G_S,A_n)=L_n,\qquad
 H^2(G_S,A_n)=W_n^\vee,\qquad
 W_n=\ker(\ell^{\mathsf T}:L_n\to F_n).
 \tag{1}
\]
The dual takes values in \(R_n\) after the usual normalization. In the map from the ordinary Selmer complex to the relaxed complex, the map in degree two is restriction \(L_n^\vee\to W_n^\vee\). Indeed the local comparison kills exactly the image of the dual of localization, as can also be seen from the Poitou–Tate sequence. [Known Sha calculation](congruent-cyclotomic-jet-57715.md#selmer-consequences-over-every-cyclotomic-layer) · [Poitou–Tate localization](https://arxiv.org/html/2603.23978v1#S2.SS3)

## The cyclotomic line in the mixed representation

Let \(\rho=\log_{13}\langle\chi_{\rm cyc}\rangle/\log_{13}(1+13)\) be the additive cyclotomic character in the generator convention. No \(\ell\in B\) has \(13\mid\ell-1\). Kronecker–Weber gives \(H^1(G_S,R_n)=R_n\rho\). Also \(H^2(G_S,R_n)=0\). By local duality the local degree-two groups vanish since the local fields at \(S\) have no \(\mu_{13}\). The dual of the locally trivial degree-two group is the localization kernel on \(H^1(G_S,\mu_{13^n})\). This group is the \(S\)-units modulo \(13^n\) by Kummer and the zero Picard group of \(\mathbb Z[S^{-1}]\). The valuations at \(S\) detect all these classes.

The connecting map \(H^0(G_S,C_n)\to H^1(G_S,A_n)\) of \(0\to A_n\to M_n\to C_n\to0\) is the Kummer isomorphism on the four generators. Thus \(H^0(G_S,M_n)=0\) and there is an exact sequence
\[
 0\to H^1(G_S,M_n)\to R_n^4\rho
   \xrightarrow{\partial_n}W_n^\vee\to H^2(G_S,M_n)\to0.
 \tag{2}
\]
Lifting the cocycle \(g\mapsto\rho(g)x\) through a section of \(M_n\to C_n\) makes its differential the cup product of the Kummer class of \(x\) with \(\rho\), up to the common cup sign. This is the cyclotomic Bockstein in relaxed cohomology.

In the ordinary Selmer complex the integral height comparison identifies the first cyclotomic Bockstein with the normalized height matrix \(H:L_n\to L_n^\vee\). Naturality for the comparison to the relaxed complex and (1) identify \(\partial_n(x\rho)\), up to a common unit, with \((Hx)|_{W_n}\). The integral identification can be made on the split CM Tate lines and then descended: restriction and trace across \(\mathbb Q(i)/\mathbb Q\) and the split idempotents contribute only \(13\)-adic units. The local comparison is nonanomalous, and the cyclotomic generator is the one used in the integral CM Bockstein. [Integral comparison on the CM lines](congruent-anticyclotomic-norm-57715.md#integral-selmer-presentations) · [Passage to the relaxed target](congruent-elliptic-unit-directions-57715.md#the-four-cubic-cofactors) · [Cyclotomic height as a Bockstein](https://ems.press/content/serial-article-files/43278#page=10)

Here \(\det H\equiv5\pmod {13}\), so \(\partial_n\) is onto. Since the annihilator of \(W_n\) is the line generated by \(\ell\), (2) gives
\[
 H^1(G_S,M_n)\simeq R_n,\qquad H^2(G_S,M_n)=0.
 \tag{3}
\]
Its image in \(R_n^4\rho\) is the line generated by \((H^{-1}\ell)\rho\). In the specified normalization \(H^{-1}\ell\equiv(1,6,12,8)^{\mathsf T}\), and \(\ell^{\mathsf T}H^{-1}\ell\equiv5\pmod {13}\), so that generator has primitive local point logarithm as well. Passing to inverse limits gives the same rank-one statement over \(\mathbb Z_{13}\). [Height matrix and fourth coefficient](congruent-height-pencil-57715.md#the-cyclotomic-and-anticyclotomic-height-matrices) · [Lean check of the dual vector](../CongruentHeights57715.lean#L108)

In the strict basis \(e_j-(\ell_j/\ell_1)e_1\), \(2\le j\le4\), the restriction \(H|_{W_n}\) has determinant \(4\) modulo \(13\). Thus the cyclotomic connecting map restricts to an isomorphism \(W_n\to W_n^\vee\), and \(L_n\) splits as this strict space and the height-dual line. [Lean check of the restricted determinant](../CongruentHeights57715.lean#L119)

Twist the integral realization of \(M\) by the tautological character over the cyclotomic \(\Lambda=\mathbb Z_{13}[[T]]\). The global Iwasawa cohomology complex is perfect and its derived reduction at \((13,T)\) is the complex for \(M_1\). By (3) and \(H^0(G_S,M_1)=0\), its reduction is one-dimensional in degree one alone. A minimal finite free representative over the local ring \(\Lambda\) consequently consists of one copy of \(\Lambda\) in degree one. This gives an arithmetic free line without asserting complex interpolation for the mixed motive.

For the cyclotomic layer \(\mathbb Q_m/\mathbb Q\) with group \(\Gamma_m\), derived specialization to \(R_n[\Gamma_m]\) and Shapiro's lemma identify the global degree-one cohomology with one free copy of \(R_n[\Gamma_m]\); the other degrees vanish. Here ramification is allowed at the primes of \(\mathbb Q_m\) over \(S\). The group-ring compatibility follows by specializing the same tautological twist, so this describes the whole finite cyclotomic tower.

## Relative Brauer group after inverting \(13\)

The elliptic Kato system gives a primitive class on the free mixed cohomology line after four augmentation divisions. Its normalized \(13\)-adic product and the finite-character complex comparison are described separately. [Primitive class and finite evaluations](congruent-point-motive-zeta-57715.md)

Let \(S_0=\operatorname{Spec}\mathbb Z[S^{-1}]\), and let \(f:\mathcal U_{S_0}\to S_0\) be the elliptic scheme with the five disjoint sections \(O,P_1,\ldots,P_4\) removed. For the proper elliptic scheme, \(R^1\mu_{13^n}\) is \(A_n\) and the relative trace identifies \(R^2\mu_{13^n}\) with \(R_n\). Purity and the localization sequence identify the five boundary terms in degree two with \(R_n^5\), mapping by their sum to \(R_n\). Its kernel is the degree-zero boundary lattice modulo \(13^n\). The extension of that kernel by \(A_n\) is \(R^1 f_*\mu_{13^n}=M_n\), using the divisor class map as in the point-motive construction. Surjectivity of the sum gives \(R^j f_*\mu_{13^n}=0\) for \(j\ge2\), and \(R^0 f_*\mu_{13^n}=\mu_{13^n}\).

In Leray, \(H^0(S_0,M_n)=0\) rules out the incoming differential to \(H^2(S_0,\mu_{13^n})\). The outgoing differential from \(H^1(S_0,M_n)\) lands in \(H^3(S_0,\mu_{13^n})=0\) by the odd-primary cohomological-dimension bound. Thus Kummer gives
\[
 0\to\operatorname{Br}(S_0)[13^n]\to
 \operatorname{Br}(\mathcal U_{S_0})[13^n]\to R_n\to0 .
 \tag{4}
\]
There are no Picard quotients here, since \(\operatorname{Pic}(S_0)=0\) and \(\operatorname{Pic}(\mathcal U_{S_0})=(\mathbb Z/2)^2\) by the existing divisor calculation, with the additional removed fiber principal. The base Brauer group in (4) is \(R_n^9\) by the rational Brauer invariant sequence at the ten primes of \(S\). Since the quotient is \(R_n\)-free, (4) splits abstractly over \(R_n\), giving \(\operatorname{Br}(\mathcal U_{S_0})[13^n]\simeq R_n^{10}\). The relative line is compatible across \(n\) by its projection to the fixed direction \(H^{-1}\ell\) times \(\rho\). Taking the direct limit gives \(\operatorname{Br}(\mathcal U_{S_0})[13^\infty]/\operatorname{Br}(S_0)[13^\infty]\simeq\mathbb Q_{13}/\mathbb Z_{13}\). The calculation uses the surface with \(13\) inverted. The normalized surface zeta value at \(s=1\), and hence the exact vanishing of \(L''(E_{57715},1)\), remain open.
