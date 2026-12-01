# Mixed central averages and the possible double pole for \(E_{57715}\)

For \(E:y^2=x^3-57715^2x\), the arithmetic rank is four and the complex analytic rank is either two or four. Take \(p=13\). The ordinary elliptic \(p\)-adic \(L\)-function has order four and its product with four inverse-branch Kubota–Leopoldt factors is a unit. The corresponding fixed-weight complex central values give a quantitative reconstruction of the regularized germ of \(L^{(p)}(E,s)\zeta^{(p)}(s)^4\). Its value at \(s=1\) detects the remaining derivative \(L''(E,1)\). [Rank and complex derivative bounds](congruent-rank-four-57715.md) · [The \(p\)-adic mixed product](congruent-point-motive-zeta-57715.md)

## A mixed first moment

Write \(N\) for the conductor of \(E\), \(a_m\) for its newform coefficients, and \(q=p^n\) with \(n\ge2\). Let \(\mathcal P_q\) be the primitive Dirichlet characters of conductor \(q\) trivial on the Teichmüller group \(\Delta_q\). They are even and number \(\varphi(q)/p\). Extend every Dirichlet character by zero on nonunits. Set \(X=\lfloor q^{1/64}\rfloor\). For \(1\le j\le4\) and \(p\nmid r\) define
\[
 A_{q,j}(r)=\mathbb E_{\chi\in\mathcal P_q}
     \overline{\chi(r)}L(E,\chi,1)L(1,\chi)^j,\qquad
 b_j(r)=\sum_{k\mid r} d_j(k)a_{r/k},
\]
where \(d_j\) counts ordered factorizations into \(j\) positive integers. Then uniformly for \(1\le r\le X\) prime to \(p\),
\[
 A_{q,j}(r)=\frac{b_j(r)}{r}+O_E(q^{-1/256}).
 \tag{1}
\]

First take \(1\le r,k\le q^{1/16}\) prime to \(p\) and consider the elliptic average
\[
 M_q(r,k)=\mathbb E_{\chi\in\mathcal P_q}
        \overline{\chi(r)}\chi(k)L(E,\chi,1).
\]
Use the finite Fourier identity for the principal cyclotomic branch with unit frequency \(x=rk^{-1}\bmod q\). The identity applies to every unit frequency and gives the sum of \(C_q(x\omega)\) over \(\omega\in\Delta_q\), where \(C_q\) is the additive coefficient of the complex modular primitive. The real part of the modular primitive would replace \(C_q(a)\) by \((C_q(a)+C_q(-a))/2\), leaving the sum unchanged. The asymmetric Fricke split, with direct height \(q^{-3/2}\), gives
\[
 C_q(x\omega)
  =\kappa_q(u-x\omega)\frac{a_u}{u}e^{-2\pi u q^{-3/2}}+O_E(q^{-1/16}),
\]
where \(u\) is the least positive index with \(ku\equiv r\omega\bmod q/p\), and \(\kappa_q\) is the Ramanujan sum divided by \(\varphi(q)\). Its values are \(1\) on the zero residue modulo \(q\) and \(-1/(p-1)\) on the nonzero multiples of \(q/p\). The uniform error accounts for the rest of the direct sum and the reflected sum. [Finite Fourier identity and uniform bounds](congruent-principal-twist-reconstruction.md#the-complex-reconstruction)

For \(\omega=1\) and \(k\mid r\), the least index is \(u=r/k\) and the Ramanujan weight is \(1\). Replacing the exponential by \(1\) then costs \(O_E(q^{-1/16})\). For \(\omega=\pm1\) in the other cases, \(ku\mp r\) is a nonzero multiple of \(q/p\), so \(ku+r\ge q/p\). For any other \(\omega\), its order \(d\) belongs to \(\{3,4,6,12\}\) and the integer
\[
 r^{\varphi(d)}\Phi_d(ku/r)
\]
is divisible by \(q/p\) and nonzero. The nonvanishing follows since \(ku/r>0\) and \(\Phi_d\) has no positive real root. Its absolute value is at most \((ku+r)^{\varphi(d)}\) by factoring over the complex roots, so \(ku+r\gg q^{1/4}\). Since \(r,k\le q^{1/16}\), all these other indices satisfy \(u\gg q^{3/16}\). The bound \(|a_u/u|\ll_E u^{-3/8}\) makes their total \(O_E(q^{-9/128})\). Thus
\[
 M_q(r,k)=
 \begin{cases}
   a_{r/k}/(r/k)+O_E(q^{-1/16}),& k\mid r,\\
   O_E(q^{-1/16}),& k\nmid r .
 \end{cases}
 \tag{2}
\]

For the Dirichlet factor set \(P_X(\chi)=\sum_{k\le X}\chi(k)/k\). For any nonprincipal character modulo \(q\), summing by complete periods gives
\[
 L(1,\chi)=\sum_{u=1}^q\chi(u)
 \left(\frac1u+D_q(u)\right),\qquad
 D_q(u)=\sum_{h\ge1}\left(\frac1{u+hq}-\frac1{hq}\right).
\]
The incomplete last period tends to zero, and \(D_q(u)\ll1/q\) uniformly by the summable termwise bound \(u/(hq)^2\). Hence \(L(1,\chi)-P_X(\chi)\) is the finite Fourier polynomial with coefficients \(\boldsymbol 1_{u>X}/u+D_q(u)\) at unit residues \(u\) between \(1\) and \(q\). Orthogonality gives a mean square \(O(X^{-1})\) for this polynomial over all characters modulo \(q\). The mean over \(\mathcal P_q\) is at most \(p\) times the all-character mean. Also \(|L(1,\chi)|+|P_X(\chi)|\ll\log(2q)\) by the same formula. Telescoping the difference of \(j\)-th powers now yields
\[
 \big\|L(1,\chi)^j-P_X(\chi)^j\big\|_{L^2(\mathcal P_q)}
     \ll (\log(2q))^{j-1} X^{-1/2},
 \tag{3}
\]
with counting probability on \(\mathcal P_q\).

The elliptic factor has \(\|L(E,\chi,1)\|_{L^2(\mathcal P_q)}\ll_E(\log(2q))^2\). To see this, use the approximate functional equation at the center for conductor \(Nq^2\). Integrate the completed twist at \(1+w\) against \(e^{w^2}/w\) on a line \(\Re w>1/2\) and shift through \(w=0\). Applying the functional equation on the new line expresses the central value as a sum of two weighted Dirichlet series with coefficients \(a_m/m\), characters \(\chi,\bar\chi\), the same weight at \(m/(\sqrt{N}q/(2\pi))\), and a root number of modulus one on the second series. The weight is the inverse Mellin transform of \(e^{w^2}\Gamma(1+w)/w\). It is bounded near zero and decays faster than any negative power at infinity by shifting its contour.

For coefficients supported on an interval of length at most \(B\), orthogonality and Cauchy–Schwarz bound the all-character second moment by \((1+B/q)\) times the sum of squared coefficients, with the harmless choice of \(B\) equal to the number of consecutive integer indices. Use this first on \(m\le q\) and then on successive dyadic intervals. The weight bounds sum the dyadic \(L^2\) norms. Indeed, Hasse and the local factors give \(|a_m|\le d_2(m)\sqrt m\), and \(d_2(m)^2\le d_4(m)\) gives
\[
 \sum_{m\le B}|a_m/m|^2\le
 \sum_{m\le B}\frac{d_4(m)}m\le (1+\log B)^4.
\]
Restricting the moments of the two weighted series to \(\mathcal P_q\) again costs at most \(p\) in the mean squares. This proves the required elliptic bound. [Twist conductor and functional equation](https://doi.org/10.1112/jlms/jds018)

By (3) and Cauchy–Schwarz, replacing \(L(1,\chi)^j\) by \(P_X(\chi)^j\) in \(A_{q,j}(r)\) costs \(O_E((\log(2q))^{j+1}X^{-1/2})\). In the expansion of \(P_X(\chi)^j\), the coefficient of \(\chi(k)\) is \(d_{j,X}(k)/k\), with factors restricted to at most \(X\), and \(k\le X^j\le q^{1/16}\). Their total mass is at most \((1+\log X)^j\). Applying (2) leaves only \(k\mid r\), where \(d_{j,X}(k)=d_j(k)\) since \(r\le X\). The two errors are \(O_E((\log(2q))^{j+1}q^{-1/128})\) and \(O_E((\log(2q))^j q^{-1/16})\). This proves (1).

## Three cutoff scales recover the germ

Write
\[
 D(s)=\sum_{(r,p)=1}\frac{b_4(r)}{r^s}
      = L^{(p)}(E,s)\zeta^{(p)}(s)^4
\]
in \(\Re s>3/2\) and use the product as meromorphic continuation. The superscripts omit the Euler factors at \(p\). The sign and exact central value yield \(L(E,1)=L'(E,1)=0\), so \(D\) has at most a double pole at \(1\). With \(P_p(s)=1-a_pp^{-s}+p^{1-2s}\), its double-pole coefficient is
\[
 c_{-2}=\frac{(1-1/p)^4 P_p(1)}{2}L''(E,1).
 \tag{4}
\]
Here \(a_{13}=-6\) and \(P_p(1)=20/13\). Denote the simple-pole coefficient by \(c_{-1}\), allowing both coefficients to vanish.

Let \(Y\asymp q^{1/512}\), fix \(c=2\), and put \(C(s)=c^{1-s}\). The finite sums
\[
 S_q(s;Y)=\sum_{\substack{r\le X\\p\nmid r}}
     A_{q,4}(r)\, r^{1-s}e^{-r/Y}
\]
satisfy
\[
 \boxed{\quad
 S_q(s;c^2Y)-2C(s)S_q(s;cY)+C(s)^2 S_q(s;Y)
 \longrightarrow (1-C(s))^2 D(s)
 \quad}
 \tag{5}
\]
uniformly on \(|s-1|\le1/16\). On this disk the right side is taken with its removable value at \(1\).

For the proof, (1) replaces \(S_q(s;Y)\) by the sum of \(b_4(r)r^{-s}e^{-r/Y}\) over all \(p\nmid r\), with error \(O_E(q^{-1/256}Y^{1+1/16})\). In fact \(|r^{1-s}|\le r^{1/16}\), and the omitted tail of the coefficient sum is smaller than any power of \(q^{-1}\) because \(X/Y\) grows as a positive power of \(q\) and \(b_4(r)\) is polynomially bounded. The same estimates hold at \(cY\) and \(c^2Y\).

Mellin inversion expresses this smoothed sum as the integral of \(D(s+w)\Gamma(w)Y^w\) over \(\Re w=1\), divided by \(2\pi i\). Shift to \(\Re w=-1/4\). Polynomial vertical growth of the fixed \(L\)-functions in the relevant strips and exponential decay of \(\Gamma\) give an error \(O_E(Y^{-1/4})\) uniformly on the disk. For \(s\ne1\), the crossed poles are \(w=0\) and the possible pole \(w=1-s\). Their total contribution is
\[
 D(s)+Y^{1-s}\bigl(U(s)+V(s)\log Y\bigr),
 \quad
 U(s)=c_{-1}\Gamma(1-s)+c_{-2}\Gamma'(1-s),\quad
 V(s)=c_{-2}\Gamma(1-s).
\]
At the three scales \(Y,cY,c^2Y\) the second term is respectively \(a\), \(C(s)(a+b)\), and \(C(s)^2(a+2b)\), with \(a=Y^{1-s}(U+V\log Y)\) and \(b=Y^{1-s}V\log c\). The three-scale combination cancels these terms exactly, and multiplies \(D(s)\) by \((1-C(s))^2\). Both the combined sum and the remaining main term are holomorphic through \(s=1\), so the identity with the shifted integrals extends there. This proves (5) with error \(O_E(Y^{-1/4}+q^{-1/256}Y^{1+1/16})\). In particular the convergence is also locally uniform for the derivatives on the interior of the disk by Cauchy's formula. [Lean check of the three-scale algebra](../CongruentPointMotiveOrder.lean)

At \(1\) the limit in (5) is \(c_{-2}(\log 2)^2\). If the analytic rank is two it is nonzero. If the analytic rank is four the limiting germ has a zero of order exactly two. For rational weights at each finite \(q\), choose an integer \(m_q>1\) with \(m_q\asymp q^{1/512}\), set \(t_q=1-1/m_q\), and take \(Y=-1/(4\log t_q)\). The finite sum at \(s=1\) on the left of (5) then reads
\[
 \sum_{\substack{r\le X\\p\nmid r}}
 A_{q,4}(r)\left(t_q^r-2t_q^{2r}+t_q^{4r}\right).
 \tag{6}
\]
Dividing (6) by the fixed real elliptic period expresses it as a homogeneous degree-four polynomial in complex logarithms of positive algebraic numbers with algebraic coefficients. In the even-character logarithm formula, pair \(a\) with \(-a\) to use the positive algebraic arguments \((1-\zeta_q^a)(1-\zeta_q^{-a})\). The same pairing holds for the \(p\)-adic logarithms. [Finite-character logarithmic formulas](congruent-point-motive-zeta-57715.md#the-unit-p-adic-product-and-the-two-logarithms)

## Exact valuation after substituting the \(p\)-adic logarithms

Write \(F(T)=\mathcal L_{p,M}(T)\in\mathbb Z_p[[T]]^\times\), and let \(\widetilde A_q(r)\) be the result of dividing \(A_{q,4}(r)\) by the real elliptic period, taking the algebraic coefficients in the fixed \(p\)-adic embedding and replacing the four complex logarithms by \(p\)-adic logarithms. The ordinary interpolation formula, with \(\eta=\bar\chi\) and \(t_\eta=\eta(\gamma)-1\), gives
\[
 \widetilde A_q(r)=
   \alpha^n\mathbb E_{\eta\in\mathcal P_q}
       \frac{\eta(r) F(t_\eta)}{\tau(\eta)} .
 \tag{7}
\]
Here \(\alpha\) is the ordinary unit root and \(\tau\) is the embedded Gauss sum. The ordinary factor at ramified conductor \(p^n\) is \(\alpha^{-n}\) and the elliptic Gauss factor is \(\tau(\eta)\). The Dirichlet factors of \(F(t_\eta)\) use \(\bar\eta\) by the inverse branch. [Ordinary interpolation](congruent-cyclotomic-jet-57715.md#exact-complex-nonvanishing-at-fixed-weight-for-the-nontrivial-twists)

Let \(\zeta=\zeta_q\), let \(\sigma\) act by \(\zeta\mapsto\zeta^\gamma\) with \(\gamma=1+p\), take \(\delta=\sigma-1\), and put \(\theta_r=\sum_{\omega\in\Delta_q}\zeta^{r\omega}\). For a unit \(b\bmod q\), write \(\langle b\rangle\) for its principal-unit class. If \(u_b\) are the coefficients of \(F\) in the finite group ring on principal-unit classes at conductor \(q\), then \(F(t_\eta)=\sum_b u_b\eta(b)\). Since \(\tau(\eta)^{-1}=\tau(\bar\eta)/q\) for these primitive even characters, the corresponding sum over Gauss indices in (7) uses
\[
 \sum_{a\bmod q}^{*}\zeta^a\,\mathbb E_{\eta\in\mathcal P_q}
       \eta(rb a^{-1})=\frac{p}{p-1}\theta_{rb}.
\]
In fact the character mean is \(1\) if \(\langle a\rangle=\langle rb\rangle\), \(-1/(p-1)\) on the other lifts with the same class modulo \(q/p\), and zero elsewhere. The total additive sum over the lifts of each unit residue modulo \(q/p\) vanishes. This proves the displayed identity. Summing over \(b\) gives
\[
 \widetilde A_q(r)=\frac{\alpha^n}{\varphi(q)}\,F(\delta)\theta_r .
\]
Reduction modulo \(\pi=\zeta-1\) sends each \(\theta_{rb}\) to \(p-1\), and the sum of the \(u_b\) is the augmentation \(F(0)\), a unit. Therefore
\[
 \boxed{\qquad v_p\bigl(\widetilde A_q(r)\bigr)=-(n-1)
           \quad (p\nmid r).\qquad}
 \tag{8}
\]
The \(p\)-adic averages of the same individual frequencies thus diverge in norm despite (1) over \(\mathbb C\).

The \(p\)-adic limit of (6) can be made zero while keeping its complex limit fixed. Choose an integer \(m_q\) prime to \(p\) with \(m_q\asymp p^{2n} q^{1/512}\) and \(m_q>p^{2n}\), and use \(t_q=1-p^{2n}/m_q\). This still has \(0<t_q<1\) and \(Y=-1/(4\log t_q)\asymp q^{1/512}\) in (5). But the rational weight \(t_q^r-2t_q^{2r}+t_q^{4r}\) belongs to \(p^{2n}\mathbb Z_p\) since \(t_q\equiv1\bmod p^{2n}\). By (8) every term after logarithm substitution has valuation at least \(n+1\). Hence the substituted finite sums converge \(p\)-adically to zero for either possible complex analytic rank. Proving the exact zero of the complex limit (6) remains the needed comparison.

## Multiplicative relations among the logarithm arguments

At every sufficiently large \(q\), the polynomial underlying (6) survives all the multiplicative relations among its algebraic arguments. To see this, let \(V_q\) be the \(\overline{\mathbb Q}\)-vector space obtained by tensoring the abelian multiplicative group generated by the \(u_a=(1-\zeta_q^a)(1-\zeta_q^{-a})\). Write
\[
 v_\chi=\sum_a\overline{\chi(a)}[u_a]\in V_q
 \qquad (\chi\in\mathcal P_q).
\]
The Galois group of the real cyclotomic field acts on \(V_q\) by permuting the \([u_a]\), and \(v_\chi\) is in its \(\chi\)-character subspace. The map \([u_a]\mapsto\log u_a\) sends \(v_\chi\) to \(-2\tau(\bar\chi)L(1,\chi)\), which is nonzero by Dirichlet nonvanishing. Thus the \(v_\chi\) are nonzero eigenvectors for distinct characters and are linearly independent. Their fourth powers are linearly independent in the symmetric algebra of \(V_q\).

For any rational \(0<t<1\) put \(W_t(r)=t^r-2t^{2r}+t^{4r}\). After period division, the formal expression for (6) in \(\operatorname{Sym}^4 V_q\) is \(\sum_{\chi\in\mathcal P_q}\lambda_\chi v_\chi^4\), where \(\lambda_\chi\) is the product of the nonzero normalized elliptic value, the fourth power of the nonzero Gauss factor from the Dirichlet logarithm formula, and
\[
 \frac{1}{|\mathcal P_q|}\sum_{\substack{r\le X\\p\nmid r}} W_t(r)\bar\chi(r).
\]
The normalized elliptic values are nonzero by ordinary interpolation for this curve. Each weight is nonzero, since \(z-2z^2+z^4=z(z-1)(z^2+z-1)\) and its only root in \((0,1)\) is irrational. The principal-unit classes of the \(r\)'s are distinct even at level \(q/p\) for large \(q\). Indeed, a collision would give \(r_1\equiv\omega r_2\bmod q/p\). For \(\omega=\pm1\) this is ruled out for distinct positive \(r_i\le X\) by \(2X<q/p\). In the other cases it is ruled out by the nonzero homogeneous cyclotomic value of absolute value at most \((2X)^4<q/p\), as in (2).

For each primitive \(\chi\), the displayed sum is the value at a primitive \(p^{n-1}\)-st root of unity of a rational polynomial of degree less than \(p^{n-1}\) supported on at most one exponent in each class modulo \(p^{n-2}\). The minimal polynomial is \(1+T^{p^{n-2}}+\cdots+T^{(p-1)p^{n-2}}\). Its multiples of degree less than \(p^{n-1}\) have coefficients constant on each such class. Since at least the \(r=1\) coefficient is nonzero, the polynomial is not a multiple. Hence every \(\lambda_\chi\) is nonzero. This formal nonvanishing concerns the polynomial before multiplying its logarithm values. The magnitude of (6) in the complex limit is still unconstrained by these multiplicative relations.
