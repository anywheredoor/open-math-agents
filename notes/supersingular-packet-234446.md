# The supersingular cyclotomic packets of 234446.a1

The genuine modular symbols at 3 give a third cyclotomic comparison for the same completed second derivative. Both supersingular Amice–Vélu functions have exact central order four, with fourth coefficient of valuation one in the packet normalization. The two leading terms also give a nonzero localization at 3 of Kato's degree-three derivative and nondegeneracy of the cyclotomic heights. [Ordinary towers and normalizations](ordinary-packet-234446.md)

## Exact initial layers

The curve $E=[1,-1,0,-79,289]$ has $N=234446$ and $\#E(\mathbb F_3)=7$, so $a_3=-3$ and its good reduction is supersingular. Kim and Pollack compute a nonzero mod-3 Kurihara number for the product of $31,43,61,103$. Their Appendix A.1.5 gives $\operatorname{Sel}_{3^\infty}(E/\mathbb Q)\cong(\mathbb Q_3/\mathbb Z_3)^4$. This uses discrete Kolyvagin derivatives of central values. Their Corollary 1.10 compares the discrete order with the complex order under complex analytic rank at most one. [Kim–Pollack, Theorem 1.1, Corollary 1.10 and Appendix A.1.5](https://arxiv.org/html/2505.09121v1)

Let $G_n$ be the order-$3^n$ quotient of $(\mathbb Z/3^{n+1})^\times$ by $\{1,-1\}$ and let $\gamma$ be the image of $4$. Use the raw packet $\Theta_n$ in units of half the least positive real period, as in the ordinary computations. The cusp and period arguments there also apply at 3. The command `python3 ordinary_packet_234446.py --supersingular --through-depth 6` reproduces the packet data using directed enclosures for every symbol. The representatives are labelled by $a^2=4^{2j}$, which gives the exponent $j$ of the class of $a$ in $G_n$.

| $n$ | Conductor | Fourier cutoff | Maximum interval width | First nonzero Taylor term modulo 3 |
| ---: | ---: | ---: | ---: | --- |
| 1 | 9 | 14,000 | $0.00001278$ | Packet identically zero over $\mathbb Z$ |
| 2 | 27 | 37,000 | $0.00042384$ | Packet identically zero over $\mathbb Z$ |
| 3 | 81 | 106,000 | $0.00283314$ | $T^{14}$ |
| 4 | 243 | 318,000 | $0.00849987$ | $2T^{32}$ |
| 5 | 729 | 920,000 | $0.04670710$ | $2T^{68}$ |
| 6 | 2187 | 2,760,000 | $0.14012213$ | $T^{194}$ |

The interval widths are rounded up in the table. The computation first fixes an integer for each symbol and then adds the masses over each wild class. Lean checks the first nonzero Taylor terms from the two integer vectors using Lucas's congruence. [Directed replay](../ordinary_packet_234446.py) · [Lean residue checks](../OrdinaryPacket234446.lean)

## Exact leading degrees and twisted valuations

Write $T=\gamma-1$ and $d_n$ for the smallest exponent with a nonzero coefficient in $\Theta_n\bmod 3$ whenever this packet is nonzero. The ring modulo 3 is $\mathbb F_3[T]/T^{3^n}$. The three-term Hecke norm relation, reduced modulo 3, gives
\[
\Theta_{n+2}\pmod{(3,T^{3^{n+1}})}
=-\Phi_{3^{n+1}}(1+T)\Theta_n=-T^{2\cdot3^n}\Theta_n.
\]
The transfer multiplies a lower polynomial representative by $\sum_{i=0}^2\gamma^{i3^n}$, which reduces to $T^{2\cdot3^n}$. As $d_n<3^n$, the first nonzero term on the right survives reduction at the next lower layer. Hence $d_{n+2}=d_n+2\cdot3^n$, and its coefficient is the negative of the previous first coefficient. Starting from the certified values gives
\[
d_n=\begin{cases}
(3^n-3)/4+8 & \text{for odd }n\ge3,\\
(3^n-1)/4+12 & \text{for even }n\ge4.
\end{cases}
\]
The first coefficient alternates between 1 and 2 in each sequence. The norm law holds before taking the tame quotient and commutes with projection to that quotient. [Mazur–Tate norm law](https://dominikbullach.github.io/MazurTate.pdf)

In both parities $d_n<\varphi(3^n)=2\cdot3^{n-1}$. At a primitive character $\chi$ of $G_n$, the element $\chi(\gamma)-1$ has 3-adic valuation $1/\varphi(3^n)$. Terms of lower degree have a coefficient divisible by 3 and therefore valuation at least 1. Terms of higher degree have valuation greater than $d_n/\varphi(3^n)$. The unique term of least valuation gives
\[
v_3(\Theta_n(\chi))=\frac{d_n}{2\cdot3^{n-1}},\qquad n\ge3 .
\]
This is the valuation of the Gauss-sum-weighted, period-normalized central value under Birch–Stevens. In particular every primitive wild twist of conductor at least 81 has nonzero central value. At conductors 9 and 27 all eight primitive wild twists have exact central vanishing by the zero packets. Consequently the base-change complex order over the real degree-$3^n$ layer is constant for $n\ge2$, by the factorization into characters and the high-layer nonvanishing. [Birch–Stevens formula](https://dominikbullach.github.io/MazurTate.pdf)

## The signed invariants

In the weight-two normalization of Gajek-Leonard and Lei, the signed pair is integral because the packet coefficients are integral and the single weight-two lift is the usual polynomial representative. Their Theorem 3.5 gives the congruence between the raw packet vector and the signed pair multiplied by the logarithm matrix at each layer. In the first row, modulo 3, this reduces up to a sign to $T^{q_n}L^{\flat}$ at odd $n$ and $T^{q_n}L^{\sharp}$ at even $n$, where $q_n=(3^n-3)/4$ or $(3^n-1)/4$, respectively. Indeed the mod-3 matrices alternate positions and contribute the cyclotomic factors of even index less than $n$ at odd $n$ and odd index less than $n$ at even $n$. The congruence is modulo $T^{3^n}$ after reducing modulo 3. Since $q_3+8<3^3$ and $q_4+12<3^4$, the first nonzero terms in the measured layers give exactly
\[
\mu^{\flat}=\mu^{\sharp}=0,\qquad \lambda^{\flat}=8,\qquad\lambda^{\sharp}=12.
\]
[Gajek-Leonard–Lei, Theorem 3.5 and Lemma 4.2](https://arxiv.org/html/2608.10911v1)

The two zero packets also give an integral factorization of the signed pair. Set $a=-3$, $\Phi_j=\Phi_{3^j}(1+T)$ and $U=aL^\sharp+L^\flat$. The first row of the signed congruence at depths one and two gives $T\Phi_1\mid U$ and $T\Phi_1\Phi_2\mid aU-\Phi_1 L^\sharp$. Hence for integral $U_1,V_1$ one has
\[
\begin{pmatrix}L^\sharp\\L^\flat\end{pmatrix}
=T\begin{pmatrix}a&-\Phi_2\\\Phi_1-a^2&a\Phi_2\end{pmatrix}
\begin{pmatrix}U_1\\V_1\end{pmatrix}.
\]
The inner matrix has determinant $\Phi_1\Phi_2$ and is invertible at $T=0$ over $\mathbb Q_3$. Modulo 3, one has $L^\sharp=-T^7V_1$ and $L^\flat=T^3U_1$. Each quotient therefore has first nonzero coefficient in degree five modulo 3. The factors $\Phi_1$ and $\Phi_2$ describe the low cyclotomic zeros in this two-component congruence. [Gajek-Leonard–Lei, Theorem 3.5 and Corollary 3.6](https://arxiv.org/html/2608.10911v1)

## Exact central order at 3

Kim and Pollack's computation of the 3-primary Selmer group implies $\Sha(E/\mathbb Q)[3^\infty]=0$, since the rational Kummer subgroup has the same corank four. The characteristic polynomial of Frobenius at 5 is irreducible modulo 3, as checked in Lean. In particular the global $H^1$ with $T_3E$ coefficients has no 3-torsion. This verifies Hypothesis 2.2 of Burns–Kurihara–Sano. Their Proposition 4.4 and Lemma 6.12 write Kato's cyclotomic class as $T^3 w$ in global Iwasawa cohomology. In the proof of their Theorem 6.2, Lemma 6.14 gives a further factor $T$ in the Coleman image of every global class, by the vanishing of the dual exponential on its base specialization in the Kummer condition. This applies to each root $\alpha,\beta$ of $X^2+3X+3$, which both have slope $1/2$. The auxiliary correction and the omitted bad Euler factors have nonzero augmentation, so are units for the $T$-adic order over the coefficient field. Thus both unbounded functions have order at least four. The logarithm matrix at $T=0$ is invertible over that field, giving $L^\sharp,L^\flat\in T^4\mathbb Z_3[[T]]$. [Burns–Kurihara–Sano, Hypothesis 2.2, Lemmas 6.12 and 6.14, and the proof of Theorem 6.2](https://kurihara.math.keio.ac.jp/bks4.pdf) · [Kim–Pollack, Appendix A.1.5](https://arxiv.org/html/2505.09121v1)

Write $S=[T^4]L^\sharp$ and $F=[T^4]L^\flat$. Let $\omega_n=(1+T)^{3^n}-1$ and $\Phi_j=\Phi_{3^j}(1+T)$. In the signed congruence put $A_j=\begin{pmatrix}-3&1\\-\Phi_j&0\end{pmatrix}$ and $C_n=A_n\cdots A_1$. The depth-five vector $R=(\Theta_5,-\Phi_5\Theta_4)^\mathsf{T}$ satisfies $R-C_5(L^\sharp,L^\flat)^\mathsf{T}\in\omega_5\mathbb Z_3[[T]]^2$. Its two packet rows have the following exact Taylor coefficients.

| Row | Degree 0 | Degree 1 | Degree 2 | Degree 3 | Degree 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\Theta_5$ | 0 | 11664 | 113724 | -50293224 | -4751699112 |
| $-\Phi_5\Theta_4$ | 0 | 1944 | 201204 | 14572872 | 784607472 |

Since the signed functions start in degree four, the coefficients in degrees zero, one and two of the quotient by $\omega_5$ are forced to be $(48,-5340,-27404)$ in the first row and $(8,-140,-852)$ in the second. Subtract their contributions to degree four to leave the residues $1864681560$ and $6564888$, respectively. The matrix at augmentation is
\[
C_5(0)=\begin{pmatrix}-3&1\\-3&0\end{pmatrix}^{5}
=\begin{pmatrix}0&9\\-27&27\end{pmatrix}.
\]
The unknown degree-three coefficients of the two quotients contribute multiples of 243. The first residue therefore equals $9F$ and the second equals $-27S+27F$, both modulo 243. This proves $F\equiv18\pmod{27}$ and $S\equiv0\pmod9$. Lean checks the two integer residue implications, which also apply to $\mathbb Z_3$ by reduction modulo 243. In particular $L^\flat$ has exact order four and $v_3(F)=2$. [Signed congruence, Theorem 3.5 and Corollary 3.6](https://arxiv.org/html/2608.10911v1) · [Lean residue check](../OrdinaryPacket234446.lean)

At $T=0$ the row of the logarithm matrix for either root $\rho\in\{\alpha,\beta\}$ is $(\rho^{-1},\rho^{-2})$ in the unbounded normalization interpolating the raw packets. This follows by diagonalizing the common constant matrix $A_j(0)$, or by taking the constant term in Definition 2.9 and Theorem 3.7 of Gajek-Leonard and Lei. The leading coefficient at degree four is therefore $\rho^{-1}S+\rho^{-2}F$. The first summand has valuation at least $3/2$ and the second has valuation one. This proves exact order four and fourth-coefficient valuation one for each unbounded branch. [Logarithm matrix and decomposition](https://arxiv.org/html/2608.10911v1)

The same calculation fixes the localized global cohomology at the augmentation. Put $\Lambda=\mathbb Z_3[[T]]$ and $R=\Lambda_{(T)}$. Since the Coleman image of every global class has a factor $T$, the exact order four of the image of Kato's class forces that class to have exact order three. Kim–Pollack's nonvanishing Kurihara number gives Kato's main conjecture localized at $(T)$ by their Theorem 1.2. Thus the localized global $H^2$ has length three over $R$. The specialization to $H^2(G_{\mathbb Q,\Sigma},V_3E)$ has dimension three by the rank-four duality sequence, where $\Sigma$ contains the places over $3N$ and infinity. As $R$ is a discrete valuation ring, length three and a three-dimensional reduction imply $H^2_{\mathrm{Iw},(T)}\cong (R/(T))^3$. This comparison uses the augmentation alone. [Kim–Pollack, Theorem 1.2 and Appendix A.1.5](https://arxiv.org/html/2505.09121v1) · [Burns–Kurihara–Sano, equation (2.2.2) and Proposition 4.4](https://kurihara.math.keio.ac.jp/bks4.pdf)

## Localization of Kato's derivative and the two heights

The depth-six refinement uses the scalar constant matrix $C_6(0)=-27I_2$. The two rows give the following exact values by the same directed computation.

| Row | Degree 0 | Degree 1 | Degree 2 | Degree 3 | Degree 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\Theta_6$ | 0 | 52488 | 29789856 | 7345631448 | 1260728996796 |
| $-\Phi_6\Theta_5$ | 0 | -34992 | -8844228 | -1649642436 | -215157353544 |

The degree-zero through degree-two coefficients of the two quotients by $\omega_6$ are $(72,14656,-1609544)$ and $(-48,5340,27404)$. Subtract their contributions to degree four to obtain $-94949686836$ and $-5594044680$. The remaining quotient terms contribute multiples of 729, so the two values are congruent to $-27S$ and $-27F$ modulo 729. It follows that
\[
S\equiv0\pmod{27},\qquad F\equiv18\pmod{27},\qquad
2S-5F\equiv18\pmod{27}.
\]
[Lean residue check](../OrdinaryPacket234446.lean)

Let $M=E(\mathbb Q)\otimes\mathbb Q_3$, $\ell=\log_\omega$ on $M$, and $W=\ker\ell$. The logarithm is nonzero since its local kernel is torsion and there are nontorsion rational points. Use the generator $T$ to identify the degree-one augmentation quotient with its coefficient field. The global Bockstein $b$ is the composite of the specialization boundary onto $H^2_{\mathrm{Iw},(T)}[T]$ with the map to $H^2_{\mathrm{Iw},(T)}/T$. The latter map is an isomorphism because this module is $(R/(T))^3$. Under the duality identification $H^2(G_{\mathbb Q,\Sigma},V_3E)\cong W^*$, this gives a surjective $b:M\to W^*$ whose kernel is the line generated by $\kappa$, the specialization of $w$ in $z=T^3w$. Here $w$ has nonzero specialization by the exact order of $z$. For either Frobenius choice $\rho$ the height $h_\rho$ induces the same Bockstein when the second variable is in $W$. [Burns–Kurihara–Sano, equation (2.2.2) and Lemmas 5.7–5.8](https://kurihara.math.keio.ac.jp/bks4.pdf)

In the generalized Rubin formula the scalar multiplying $\ell(x)$ in $h_\alpha(x,\kappa)$ is, up to a common nonzero factor, $(1-\alpha^{-1})^{-1}(1-\beta^{-1})(\alpha^{-1}S+\alpha^{-2}F)$. For $h_\beta$ exchange the roots. The common factor changes the period and removes Euler factors away from 3. The finite-character interpolations of the two roots use the same changes, and both functions have order four, so only the augmentation of this factor contributes. Using $\alpha+\beta=-3$ and $\alpha\beta=3$, the difference of the displayed scalars is
\[
\frac{(\beta-\alpha)(2S-5F)}{3(\alpha-1)(\beta-1)}
=\frac{(\beta-\alpha)(2S-5F)}{21}.
\]
It is nonzero by the depth-six residue. Thus some $x$ has $h_\alpha(x,\kappa)\ne h_\beta(x,\kappa)$, and $\kappa$ lies outside $W$ because the heights agree when the second variable is in $W$. In particular the localization of $\kappa$ at 3 is nonzero. [Burns–Kurihara–Sano, Theorem 6.2](https://kurihara.math.keio.ac.jp/bks4.pdf) · [Lean numerator identity](../OrdinaryPacket234446.lean)

It follows that $b|_W$ is an isomorphism, so the common height restriction to $W$ is nondegenerate. In the splitting $M=W\oplus\mathbb Q_3\kappa$ the line is orthogonal to $W$ for both heights by the same formula and symmetry. Its self-pairing is nonzero for each height because the leading coefficient for each root and $\ell(\kappa)$ are nonzero. Thus both full cyclotomic height pairings are nondegenerate.

For any fixed rational basis $P$ of the Mordell–Weil group modulo torsion, write $\operatorname{Reg}_\rho(P)$ for the determinant in that basis and $c_\rho=(1-\rho^{-1})^{-1}(1-\rho'^{-1})$ for the Euler scalar, with $\rho'$ the other root. The orthogonal splitting also gives equality of the two quotients
\[
\frac{c_\alpha[T^4]L_\alpha}{\operatorname{Reg}_\alpha(P)}
=\frac{c_\beta[T^4]L_\beta}{\operatorname{Reg}_\beta(P)}\in\mathbb Q_3^\times.
\]
Indeed in a basis formed by a basis of $W$ followed by $\kappa$, the determinant is the common fine determinant times the line height, and the latter is the numerator times $\ell(\kappa)$ and the common period and Euler normalization. The change of basis contributes the same square to both branches. The complex comparison with this quotient would require the conjectural leading-term relation. [Burns–Kurihara–Sano, Theorem 6.2 and Corollary 6.7](https://kurihara.math.keio.ac.jp/bks4.pdf)

## The same real limit

For $\eta_n=\zeta_{3^{n+1}}+\zeta_{3^{n+1}}^{-1}$, put $\mathcal A_n=\Theta_n\eta_n$. The fixed-frequency calculation for the real normalized traces applies at 3 with the two tame elements $1,-1$. The two frequencies are the fixed signed frequencies, so only the usual positive diagonal contributes to the limit. Folding the Mellin weights using the Euler recurrence at 3 gives the same real limit $\Lambda''(1)$ as before. The finite-character valuations approach $3/8$, with different corrections in the two parities. [Additive trace comparison and Mellin weights](cyclotomic-additive-traces-234446.md)

The cyclic trace module $P_n=\mathbb Z[G_n]\eta_n$ is again $\mathbb Z[Y]/\Phi_{3^n}(Y)$ with $Y$ acting as $\gamma$, by the additive trace Gram calculation. Thus the $3$-part of the index of $\mathbb Z[G_n]\mathcal A_n$ in $P_n$ is exactly $3^{d_n}$. Globally, the $3$-part gives containment $\mathcal A_n\in T^{d_n}P_n$, since that quotient has only $3$-power order. As $d_n<\varphi(3^n)$, one still has $3P_n\subset T^{d_n}P_n$. The normalized trace dual of this last lattice lies in $\tfrac13 D_{0,n}$, whose shortest nonzero vector has length $\sqrt{2\cdot3^{n-1}}/3$. The larger exponent at 3 therefore still precludes fixed-denominator Euclidean approximation using the local index alone. The remaining complex step is exact vanishing of the unshifted signed real pairing. [Normalized dual of the trace lattice](cyclotomic-trace-dual-234446.md)

The relative trace filtration gives the exact local valuations of the additive numbers themselves, together with the unit residues of their normalized absolute and relative norms. [Valuation filtration and unit residues](cyclotomic-additive-traces-234446.md)
