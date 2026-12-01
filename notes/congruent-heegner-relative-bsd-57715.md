# Relative complex leading terms and regulators in the genus tower

Let \(E=E_{57715}\), \(p=13\), \(F=\mathbb Q(\sqrt{-2135455})\), and \(F_r/F\) be the degree-\(p^r\) anticyclotomic layers. For every \(r\ge1\), the quotient of the complex leading terms on the two adjacent layers, divided by the corresponding quotient of periods, regulators, Tamagawa numbers and torsion factors, is a positive rational number of \(13\)-adic valuation exactly two. This agrees with the growth of the \(13\)-primary Tate–Shafarevich groups in those layers. The relative statement cancels the unresolved base leading term by Artin formalism and does not require its analytic rank. [Ordinary module and character orders](congruent-heegner-genus-tower-57715.md)

## An integral point after cubic division

Put \(N=p^r\), \(t=N/p\), \(b=N-t\), \(q=p^{r+1}\), and choose a generator \(g\) of \(G=\operatorname{Gal}(F_r/F)\). Let \(H=\langle g^t\rangle\) be the order-\(p\) step subgroup. Use the genus-weighted trace of the conductor-\(q\) Heegner point to \(F_r\), transported to \(E\), and call the resulting global point \(P_q\). More explicitly, in the full ring class field this trace weights the prime-to-\(p\) subgroup by \(\chi\), and the quadratic isomorphism then sends the \(\chi\)-eigenspace to the invariant space. Work modulo torsion from now on. Define
\[
C_r=(g^t-1)P_q,
\quad L_r^\mathrm{new}=\ker(\operatorname{Norm}_{H})\cap(E(F_r)/\mathrm{tors}).
\]
The choice \(g^t-1\) lands directly in the integral kernel of the trace. On the primitive rational component \(g-1\) is invertible, and define \(D_r=(g-1)^{-3}C_r\) there. Then \(D_r\) belongs to the global lattice \(L_r^\mathrm{new}\), and \(\mathbb Z[G]D_r\) has index prime to \(p\) in this lattice.

For the integral check at \(p\), write \(e\) for the rational idempotent of the primitive component. The ordinary class satisfies \(\kappa_\infty=(g-1)^3 z_\infty\), with \(z_\infty\) the primitive free generator from the genus computation. Its image \(z_r\) generates the free group-ring summand of \(E(F_r)\otimes\mathbb Z_p\). Indeed this is the split summand in degree one of the minimal Selmer complex, and remains split after finite specialization. The other summands are invariant at this level. On the primitive component the lower-conductor correction in the ordinary regularization is zero, so \(eP_q=\alpha^{r+1}(g-1)^3 e z_r\), with \(\alpha\) the ordinary \(p\)-unit. Thus
\[
D_r=\alpha^{r+1}(g^t-1)z_r\quad\text{in }E(F_r)\otimes\mathbb Q_p.
\]
In the free group-ring summand the kernel of the trace to the previous layer is exactly \((g^t-1)\mathbb Z_p[G]\), and \(g^t-1\) kills the other summands. This proves both integrality and generation at \(p\). At any other rational prime, the inverse of \(g-1\) on the primitive lattice is an integral operator there. In fact if \(Q_N(X)=(\Phi_N(X)-p)/(X-1)\), the inverse equals \(-Q_N(g)/p\), because \(\Phi_{p^r}(1)=p\) and \(\Phi_N(g)=0\) on the primitive space. This proves global integrality. [Ordinary normalization of the genus trace](congruent-heegner-genus-kolyvagin-57715.md#norm-relations-after-twisting) · [Finite specialization of the split summand](congruent-heegner-genus-tower-57715.md#integral-calculation)

Write \(I_r=[L_r^\mathrm{new}:\mathbb Z[G]D_r]\), so \(I_r\) is finite and prime to \(p\). On the primitive component \(\mathbb Z[G]D_r\) has basis \(g^jD_r\) for \(0\le j<b\), and \(\mathbb Z[G]C_r\) has index \(p^3\) in it, the absolute determinant of \((g-1)^3\). With the absolute Néron–Tate height, their regulators satisfy
\[
\operatorname{Reg}_{\mathrm{abs}}(\mathbb Z[G]C_r)=p^6 I_r^2\operatorname{Reg}_{\mathrm{abs}}(L_r^\mathrm{new}).
\]

## Fourier determinant and the two height normalizations

Let \(\mathcal G_q\) be the Gross–Zagier factor with respect to the absolute height, so that for every character \(\psi\) of exact order \(N\),
\[
L'_\psi(1)=\mathcal G_q N^2\widehat h_{\mathrm{abs}}(e_\psi P_q),
\qquad L_\psi(s)=L(E_1/F,\chi\psi,s).
\]
The factor \(N^2\) comes from the unnormalized \(\chi\psi\)-weighted sum in Gross–Zagier, which equals \(N e_\psi P_q\) after transport to \(E\). The isomorphism preserves the canonical height. The theorem's constant is common because the conductor is \(q\), the level is 32 and its prime 2 splits in \(F\). The ratio of \(\mathcal G_q\) to \(\Omega_{1,\mathbb C}/(\sqrt{|D_F|}\,q)\) is a rational \(p\)-unit. Indeed the Petersson norm divided by modular degree is the complex period up to the square of the Manin constant, by pullback of the differential and integration, and the remaining normalizing constants are powers of 2. The parametrization used here is the degree-two map from the genus-one model of \(X_0(32)\) to \(E_1\). Its Manin constant is a \(13\)-unit by the good-prime result for the optimal quotient and because this last isogeny has degree two. [Cai–Shu–Tian, Theorem 1.1](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=5) · [Level-32 map](congruent-heegner-level32-57715.md) · [Manin constant at good primes](https://doi.org/10.4171/jems/1367)

The height Gram matrix of the \(b\) vectors \(g^j C_r\) is obtained from the diagonal matrix of primitive character heights by the square Fourier change of basis with entries \(\psi(g)^j\). This uses orthogonality for the Hermitian extension of the Galois-invariant height form. The squared absolute determinant of the Fourier matrix is the absolute discriminant \(\Delta_N\) of \(\Phi_N\). Furthermore \(\prod_{\psi\,\mathrm{prim}}|\psi(g)^t-1|^2=p^{2t}\), since the primitive \(p\)-th roots each occur \(t\) times. Consequently
\[
\operatorname{Reg}_{\mathrm{abs}}(\mathbb Z[G]C_r)
=\Delta_N\,p^{2t}(\mathcal G_qN^2)^{-b}\prod_{\psi\,\mathrm{prim}}L'_\psi(1).
\]

The sum of the old and new global lattices inside \(E(F_r)/\mathrm{tors}\) has index \(p^t\). Away from \(p\), the projector \(\operatorname{Norm}_H/p\) is integral. At \(p\) the old invariant lattice in the free group-ring summand maps onto \(p\mathbb Z_p[G/H]\) under the quotient map, and the new lattice is its kernel before projection. The four trivial summands are all old. For the integral descent of the old lattice, the inclusion of the old global points in the invariant quotient modulo torsion has cokernel killed by \(p\). At \(p\), absence of \(p\)-primary torsion makes invariants on the quotient coincide with old points after completion. Thus no further index enters. The old and new spaces are orthogonal for the absolute canonical height, and the absolute height restricts unchanged to the old field. The exact adjacent identity is therefore
\[
\frac{\prod_{\psi\,\mathrm{prim}} L'_\psi(1)}{\operatorname{Reg}_{\mathrm{abs}}(E/F_r)/\operatorname{Reg}_{\mathrm{abs}}(E/F_{r-1})}
=\frac{(\mathcal G_qN^2)^b}{\Delta_N}\,p^6 I_r^2.
\]

In the number-field BSD formula the regulator \(\operatorname{Reg}_{K}\) uses the height relative to \(K\), which is \([K:\mathbb Q]\) times the absolute height. Consequently its adjacent quotient is the absolute regulator quotient above times \((2N)^b p^{t+4}\). Here \(t+4\) is the Mordell–Weil rank in the previous field. This scaling is needed before taking a valuation. [Normalized and unnormalized number-field regulators](https://doi.org/10.1017/fms.2024.133)

## The relative \(13\)-part

Write \(\mathscr P_K\) for the BSD period factor, including the inverse square root of the absolute field discriminant, the finite corrections to a global differential, the component groups and the inverse square of the torsion order. Conductor–discriminant gives
\[
\sqrt{|D_{F_r}|/|D_{F_{r-1}}|}=(\sqrt{|D_F|}\,q)^b,
\]
because the \(b\) new characters have conductor \(q\mathcal O_F\). Every archimedean place is complex. The differential of the short Weierstrass model of \(E\) has complex period \(\Omega_{1,\mathbb C}/57715\) by the twisting change of variables. It is minimal at primes over \(p\), and all corrections at other primes are powers of their residue norms, hence rational \(p\)-units. There is no \(p\)-torsion over the tower by residual irreducibility, and all component groups have order prime to \(p\) because the bad reduction is potentially good. Therefore
\[
\frac{\mathscr P_{F_r}}{\mathscr P_{F_{r-1}}}
=\left(\frac{\Omega_{1,\mathbb C}}{\sqrt{|D_F|}\,q}\right)^b\times\text{a positive rational \(p\)-unit}.
\]
[Conductor–discriminant formula](https://www.jmilne.org/math/CourseNotes/CFTc.pdf#page=174) · [Local tower conditions](congruent-heegner-genus-tower-57715.md#base-and-control-conditions)

By Artin formalism \(L^*(E/F_r,1)/L^*(E/F_{r-1},1)=\prod_{\psi\,\mathrm{prim}}L'_\psi(1)\). Here each leading term is taken at the actual analytic order. This is true whether the base order over \(\mathbb Q\) is two or four. The displayed identities show that the quotient of adjacent BSD-normalized leading terms is a positive rational: the complex period powers cancel, and all the remaining factors are rational. Moreover \(v_p(\Delta_N)=r b-t\), either from the power-of-\(p\) cyclotomic discriminant or from \(\Phi'_N(\zeta)=N\zeta^{N-1}/(\zeta^t-1)\) at a primitive root. Its valuation is exactly
\[
\underbrace{2rb+6-(rb-t)}_{\text{absolute regulator calculation}}
-\underbrace{(rb+t+4)}_{\text{relative-height scaling}}=2.
\]
The factor \(I_r\) is a \(p\)-unit by the integral cubic division. The previously computed \(\Sha(E/F_r)[13^\infty]\simeq(\mathbb Z/13^r)^2\) gives the same adjacent growth. This proves the relative \(13\)-part at every step of this explicit tower. The base normalization and the vanishing of \(L''(E_{57715},1)\) remain open. [Lean checks of the cubic denominator and the valuation calculation](../HeegnerGenusTower57715.lean)
