# The primitive cyclotomic class and the complex comparison for the point motive

The point motive \(M=[\mathbb Z^4\to E_{57715}]\) has a free rank-one relaxed cyclotomic cohomology module at \(13\). The ordinary Kato class maps to a fourth power of the augmentation parameter times a generator of this module. A product of the ordinary elliptic \(p\)-adic \(L\)-function and four Kubota–Leopoldt factors has a nonzero value at the augmentation. The finite-character evaluations have a precise logarithmic counterpart over \(\mathbb C\). The untwisted complex second derivative remains open. [Point-motive cohomology](congruent-point-motive-cyclotomic-57715.md)

## A primitive class from the elliptic Kato system

Write \(p=13\), \(A=T_p E\), \(B=T_p M\), \(C=\mathbb Z_p^4\), and \(\Lambda=\mathbb Z_p[[T]]\), where \(T=\gamma-1\) and \(\gamma\) has cyclotomic value \(1+p\). Use the inverse tautological action on \(\Lambda\) for global Iwasawa cohomology. All complexes below use the set of primes \(S\) in the point-motive calculation. Write \(j:H^1_{\rm Iw}(A)\to H^1_{\rm Iw}(B)\) for the map induced by \(A\hookrightarrow B\).

The constant representation \(\mathbb Z_p\) has Iwasawa complex \([\Lambda\xrightarrow{T}\Lambda]\) in degrees zero and one, up to isomorphism of complexes. Its base cohomology is \(\mathbb Z_p\) in each of those degrees. The base Bockstein is the normalized cyclotomic character, a generator of \(H^1(G_S,\mathbb Z_p)\) by Kronecker–Weber. Thus a minimal free representative has rank one in each degree and differential \(T\) times a unit. In particular \(H^0_{\rm Iw}(C)=0\) and \(H^1_{\rm Iw}(C)=(\Lambda/(T))^4\).

The Iwasawa long exact sequence of \(0\to A\to B\to C\to0\) begins in degree one with
\[
 0\longrightarrow H^1_{\rm Iw}(A)\xrightarrow{j}H^1_{\rm Iw}(B)
    \longrightarrow (\Lambda/(T))^4 .
\]
The quotient map on \(H^1_{\rm Iw}(B)/T\) identifies its free rank-one specialization with the height-dual line \((H^{-1}\ell)\rho\). This follows from the base-change map for \(B\) and the specialization \(H^1_{\rm Iw}(C)\to H^1(G_S,C)\), which is an isomorphism by the constant complex. Hence the kernel is exactly \(T H^1_{\rm Iw}(B)\), and \(j\) is an isomorphism onto it. [Finite and Iwasawa cohomology of \(B\)](congruent-point-motive-cyclotomic-57715.md#the-cyclotomic-line-in-the-mixed-representation)

The normalized Kato element \(z_E\) generates \(T^3H^1_{\rm Iw}(A)\) by the integral third-derivative calculation. The extra primes in \(S\) have local \(A/p\)-cohomology zero, so enlarging the set from the bad primes and \(p\) does not change that cohomology calculation. If the Kato element is written with the larger imprimitive Euler product, the additional Euler polynomials at the augmentation are units: their values there are \(\#E(\mathbb F_\ell)/\ell\). Thus
\[
 z_M=T^{-4}j(z_E)
\]
is a well-defined generator of \(H^1_{\rm Iw}(B)\) with the same choice of period and auxiliary units as \(z_E\). [Primitive third Kato derivative](congruent-third-kato-derivative-57715.md#the-integral-cohomology-of-the-cyclotomic-tower) · [Kato normalization and derivative formula](https://kurihara.math.keio.ac.jp/bks4.pdf)

There is a cochain description of the additional division by \(T\). For \(a\in H^1_{\rm Iw}(A)\), its specialization corresponds to a Kummer vector \(x\in C\). Choose a lift \(b\) of \(x\) in the mixed representation, with differential reducing to \(j(a)\) at \(T=0\); this is possible because the two specialized cocycles represent the same class. Then \((j(a)-db)/T\) represents \(j(a)/T\). Its projection to \(C\) at \(T=0\) is \(g\mapsto\rho(g)x\), since the inverse tautological action on \(x\) is \((1+T)^{-\rho(g)}\). In particular the projection of \(z_M\bmod T\) is the cyclotomic character times the same primitive vector as the third derivative of \(z_E\), with this choice of signs.

## The unit \(p\)-adic product and the two logarithms

Use the period-normalized ordinary series \(\mathcal L_p(E,T)=T^4U_E(T)\), where \(U_E(0)\equiv4\bmod13\). For the trivial-branch Kubota–Leopoldt pseudomeasure write \(\mathscr Z_p(T)\in T^{-1}\Lambda\), with evaluation at \(\langle\cdot\rangle^{1-s}\) equal to \(\zeta_p(s)\). The pole of \(\zeta_p(s)\) at \(s=1\) has residue \(1-1/p\). With \(T=(1+p)^{1-s}-1\), this gives
\[
 (T\mathscr Z_p(T))\big|_{T=0}
   =-(1-1/p)\log_p(1+p)\equiv1\pmod {13}.
\]
Indeed \(\log_p(1+p)/p\equiv1\bmod p\). Integrality of \(T\mathscr Z_p\) comes from regularizing the pseudomeasure with a topological generator of the principal units. For the involution \(\iota(T)=(1+T)^{-1}-1\), it follows that
\[
 \mathcal L_{p,M}(T)=\mathcal L_p(E,T)\,\mathscr Z_p(\iota(T))^4
    \in\Lambda^\times,\qquad
 \mathcal L_{p,M}(0)\equiv4\pmod {13}.
 \tag{1}
\]
This product defines a specific arithmetic normalization. An isomorphism from the mixed cohomology line to \(\Lambda\) can send \(z_M\) to this unit, and such an isomorphism is not yet a mixed reciprocity theorem. [Ordinary elliptic coefficient](congruent-height-pencil-57715.md#the-cyclotomic-and-anticyclotomic-height-matrices) · [Kubota–Leopoldt pole and residue](https://pub.math.leidenuniv.nl/~vonkjb/teaching/2021_topics/Topics.pdf#page=45)

For a nontrivial finite principal character \(\eta\) of conductor \(f=p^{m+1}\), the elliptic evaluation at \(\eta\) is the normalized algebraic value involving \(\tau(\eta)L(E,\bar\eta,1)/\Omega_E^+\) times a \(p\)-adic unit. Set \(\chi=\bar\eta\), so the Dirichlet evaluations via \(\iota\) are \(L_p(1,\chi)\). With \(g(\bar\chi)=\sum_a\bar\chi(a)\zeta_f^a\),
\[
 \begin{aligned}
  L(1,\chi)
     &=-g(\bar\chi)^{-1}\sum_a \bar\chi(a)\log |1-\zeta_f^a|,\\
  L_p(1,\chi)
     &=-g(\bar\chi)^{-1}\sum_a \bar\chi(a)\log_p(1-\zeta_f^a).
 \end{aligned}
\]
The complex formula follows by Fourier expansion of \(-\log(1-r\zeta_f^a)\) and evenness as \(r\uparrow1\). The second is Leopoldt's formula for these ramified twists, where \(\chi(p)=0\). Thus the same algebraic coefficients and numbers \(1-\zeta_f^a\) occur in the two logarithmic sums. In the \(p\)-adic expression the fourth power of the Dirichlet value cancels the known valuation \(4/\varphi(p^m)\) of the normalized elliptic value. Indeed \(v_p(L_p(1,\chi))=-1/\varphi(p^m)\) from the unit numerator of the pseudomeasure. The complex product \(L(E,\chi,s)L(\chi,s)^4\) is entire for these nontrivial characters and its value at \(1\) is nonzero, with complex logarithms in the corresponding factors. [Elliptic finite-character evaluations](congruent-cyclotomic-jet-57715.md#exact-complex-nonvanishing-at-fixed-weight-for-the-nontrivial-twists) · [Leopoldt's formula](https://www.math.mcgill.ca/darmon/pub/Articles/Research/61.Durham-ES/durham.pdf#page=4)

## A constraint on passing to a complex limit

Primitive characters of arbitrarily high \(p\)-power order can be chosen to tend to the trivial character on every positive integer prime to \(p\) in the complex topology. To see this, fix distinct primes \(\ell_1,\ldots,\ell_r\ne p\). Their cyclotomic logarithms \(\rho(\ell_i)\) are linearly independent over \(\mathbb Z\). A relation would make the positive rational product of powers of these primes a root of unity in \(\mathbb Q_p\), hence equal to one. For a nonzero integer Fourier vector \(b\), the sum \(\sum_i b_i\rho(\ell_i)\) has finite valuation. When \(m\) exceeds that valuation plus one, the average of \(\prod_i\eta(\ell_i)^{b_i}\) over the characters of exact order \(p^m\) is zero: subtract the sum over the multiples of \(p\) from the full exponential sum modulo \(p^m\). Weyl's criterion gives equidistribution at each finite set of primes. Choosing successively smaller neighborhoods of the identity at increasing finite sets gives the asserted sequence.

Along such a sequence the uncompleted elliptic twists converge to \(L^{(p)}(E,s)\) locally uniformly for \(\Re s>3/2\), by absolute convergence and domination. The superscript omits the factor at \(p\), which is absent from every ramified twist and is regular and nonzero at \(1\) in the base function. The conjugate twists have the same convergence. There is no locally bounded subsequence on a connected conjugation-invariant open set containing this half-plane and a real interval about \(1\). If there were, the normal-family theorem and uniqueness of continuation would give the same limits for the twists and conjugate twists throughout the set. Choose a real \(\sigma<1\) near \(1\) with \(L^{(p)}(E,2-\sigma)\ne0\). The complex functional equation of a twist of conductor \(N_\eta=N_E f^2\) gives
\[
 |L(E,\eta,\sigma)|
 =\left(\frac{\sqrt{N_\eta}}{2\pi}\right)^{2-2\sigma}
   \frac{\Gamma(2-\sigma)}{\Gamma(\sigma)}
   |L(E,\bar\eta,2-\sigma)|.
\]
The right side diverges along the subsequence, contradicting local boundedness at \(\sigma\). The unit identity (1) therefore supplies no normal-family passage from the elliptic twists to the complex Taylor expansion at the base center. [Twist conductor and functional equation](https://doi.org/10.1112/jlms/jds018)

The same conclusion holds for the mixed products \(F_m(s)=L(E,\eta_m,s)L(\eta_m,s)^4\). Suppose a subsequence were locally bounded on such an open set. Its holomorphic limit along a further subsequence would have to agree with \(L^{(p)}(E,s)\zeta^{(p)}(s)^4\) off \(1\), by uniqueness from the half-plane of absolute convergence. The limit of the conjugate products follows by conjugation. In \(\Re s>1\) the Dirichlet factors converge to the nonzero \(\zeta^{(p)}(s)\) by their absolutely convergent series. Dividing therefore forces the elliptic factors and their conjugate twists to converge to \(L^{(p)}(E,s)\) there within the open set.

For a point \(s\) in a sufficiently small disk about \(1\) on the left of \(\Re s=1\), apply the elliptic functional equation and this last convergence at \(2-s\). Away from the isolated zeros of \(L^{(p)}(E,2-s)\) it gives \(|L(E,\eta_m,s)|\gg_s f_m^{\,2(1-\Re s)}\), where \(f_m\) is the twisting conductor. Local boundedness of the mixed product then gives
\[
 \limsup_m \frac{\log |L(\eta_m,s)|}{\log f_m}
 \le-\frac{1-\Re s}{2}\quad(\Re s<1).
\]
On the right of \(\Re s=1\) the corresponding limit is zero. Choose a real center \(s_*>1\) and a circle about \(s_*\) contained in the disk about \(1\) with a nonempty left arc. On that circle the normalized logarithms are uniformly bounded above by a constant. In fact the partial sums of a nonprincipal character of conductor \(f_m\) are bounded by \(f_m\), so Abel summation gives \(|L(\eta_m,s)|\ll f_m\) uniformly on compact subsets of \(\Re s>0\). The submean inequality for \(\log |L(\eta_m,s)|\), followed by the upper form of Fatou's lemma, bounds the limiting value at \(s_*\) by the mean of the last displayed bounds. This mean is strictly negative: the isolated elliptic zeros and the points on the line \(\Re s=1\) have angular measure zero. But the limiting value at \(s_*\) is zero by absolute convergence. This contradiction rules out locally bounded subsequences of the mixed products as well, independently of the order at the untwisted center.

The special-value theorems for proper regular arithmetic surfaces identify the conjectural zeta formula at \(1\) with BSD for the Jacobian. The Brauer calculation for the punctured surface and the primitive class above are arithmetic inputs to a proposed comparison. A complex regulator or separate complex estimate at \(1\) is still required to decide the base vanishing. [Flach–Siebel, Theorem 6.1](https://arxiv.org/html/1909.07465v1) · [Lean checks of the finite character sums and four-pole cancellation](../CongruentPointMotiveOrder.lean)

Weighted averages of the mixed central values nevertheless recover the regularized complex germ through \(1\). The same averages with \(p\)-adic logarithms have an exact valuation, which allows the substituted limit at \(1\) to be made zero by varying the rational cutoff. [Mixed averages and the double-pole coefficient](congruent-point-motive-mixed-averages-57715.md)
