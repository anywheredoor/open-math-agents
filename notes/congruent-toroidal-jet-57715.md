# A compact torus period for the remaining complex derivative

The [differential and cocycle calculation](congruent-toroidal-cocycle-57715.md) gives the exterior derivative of this family and a convergent theta test using the same norm-one unit.

Let \(d=57715\), \(E=E_d:y^2=x^3-d^2x\), and \(K=\mathbb Q(i)\). Let \(\psi\) be the CM Hecke character of infinity type \((1,0)\), and \(\chi=\psi\,\mathrm N^{-1/2}\) its unitary normalization, so \(L_K(\chi,1/2+s)=L(E,1+s)\). The known arithmetic rank is four, and the two exact complex possibilities are order two and order four. The vanishing of a single compact torus period of an explicitly chosen second Eisenstein derivative on \(\mathrm{GL}_2(\mathbb A_K)\) is equivalent to order four. The first four Eisenstein coefficients form one generalized Hecke chain, and the torus integration map on this chain has rank zero or two according to the two possible complex orders. [Descent and exact complex alternatives](congruent-rank-four-57715.md)

## The fixed quadratic torus and an exact test section

Use \(F=K(\sqrt3)=\mathbb Q(\zeta_{12})\) and the torus of multiplication on \(F\) as a two-dimensional \(K\)-space. With row coordinates \(\rho(x,y)=y+x\sqrt3\), its matrix for \(a+b\sqrt3\) is
\[
i(a+b\sqrt3)=
 \begin{pmatrix}a&3b\\ b&a\end{pmatrix},\qquad
\det i(a+b\sqrt3)=a^2-3b^2.
\]
Let \(\eta\) be the quadratic Hecke character of \(F/K\) and \(\chi_F=\chi\circ N_{F/K}\). The character \(\eta\) is the base change to \(K\) of the rational quadratic character of \(\mathbb Q(\sqrt3)\). Artin formalism gives
\[
L_F(\chi_F,\tfrac12+s)
=L_K(\chi,\tfrac12+s)L_K(\chi\eta,\tfrac12+s)
=L(E_d,1+s)L(E_{3d},1+s).
\tag{1}
\]
The companion factor has exact nonzero center. For \(173145=3d\), the counts in \(2x^2+y^2+8z^2=173145\) are 448 with \(z\) even and 320 with \(z\) odd, so its signed Tunnell coefficient is 128. [Existing companion calculation](congruent-spectral-isogeny-57715.md#an-exact-reduction-to-two-3-torsion-points) · [Tunnell's formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf)

Choose a Schwartz function \(\Phi\) on \(\mathbb A_F\). At an unramified finite place of \(\chi_F\) use the indicator of \(\mathcal O_{F,v}\). At a ramified finite place use \(\overline{\chi_{F,v}(z)}\,\mathbf 1_{\mathcal O_{F,v}^\times}(z)\). At both complex places, ordered to restrict to the chosen embedding of \(K\), use \(z e^{-2\pi|z|^2}\) in the convention \(\chi_\infty(z)=(z/|z|)^{-1}\). This cancels the angular component of the torus character. Put \(\varphi(x,y)=\Phi(\rho(x,y))\), and let \(E_s(g)\) be the Eisenstein series formed by summing the Godement section
\[
f_s(g)=\int_{\mathbb A_K^\times}
\varphi((0,1)zg)\,\chi(\det(zg))\,|\det(zg)|_K^{1/2+s}\,d^\times z
\]
over \(B(K)\backslash\mathrm{GL}_2(K)\), where \(B\) is the upper triangular Borel and \(z\) acts as a scalar matrix. This is the normalized induction with diagonal characters \(\chi|\cdot|^s,\chi^{-1}|\cdot|^{-s}\). The meromorphic continuation is regular near zero: the inducing character has nontrivial angular component, and the only possible Eisenstein poles in this normalization require the inducing squared character to be a pure norm power.

The period \(\mathcal P_T E_s(1)\), with \(T=i(F^\times)\) and quotient \(T(K)Z(\mathbb A_K)\backslash T(\mathbb A_K)\), unfolds to the Tate integral of \(\Phi\) against \(\chi_F|\cdot|_F^{1/2+s}\). The row \((0,1)\) maps to \(1\in F\), and \(B(K)\backslash\mathrm{GL}_2(K)\) corresponds to \(K^\times\backslash F^\times\), so there is no right-translate multiplier in the integral. With finite unit volumes one, the finite integrals give precisely the finite Euler factors of (1), including factor one at the ramified places. At a complex place polar coordinates give
\[
G(s)=\int_0^\infty 2r^{2s+2}e^{-2\pi r^2}\,\frac{dr}{r}
     =(2\pi)^{-1-s}\Gamma(1+s).
\]
Thus for a fixed nonzero measure constant \(c_T\),
\[
\mathcal P_T E_s(1)=c_T\,G(s)^2 L(E_d,1+s)L(E_{3d},1+s).
\tag{2}
\]
This is an identity of meromorphic functions from absolute convergence and then continuation, with no local factor depending on \(s\) omitted. Torus integration over the compact quotient commutes with derivatives near zero. [Hecke's torus unfolding in this normalization, Cornelissen–Lorscheid, Theorem 3.2](https://pure.mpg.de/pubman/item/item_3121748_2/component/file_3121749/lorscheid_toroidal_oa_2012.pdf#page=6)

## Finite level and the real torus in the quotient

The quartic field has discriminant \(144=(-4)\cdot12\cdot(-3)\). Its Minkowski ideal class bound is \(18/\pi^2<2\), hence it has class number one. The character \(\chi\) has conductor dividing \(4d\mathcal O_K\), and the character \(\chi_F\) is trivial on local units congruent to one modulo \(4d\mathcal O_F\). For the latter, the norm of \(1+4d\,x\) is congruent to one modulo \(4d\mathcal O_K\). Each finite section is therefore fixed under right multiplication by the embedded subgroup of such units. The finite components of the torus quotient at this level can be represented by a quotient of \((\mathcal O_F/4d\mathcal O_F)^\times\), since finite ideles can be made units by principal ideals. In the archimedean quotient \(F_\infty^\times/K_\infty^\times\), the coordinate is the ratio \(z_1/z_2\in\mathbb C^\times\). The unit \(\varepsilon=2+\sqrt3\) has ratio \(\varepsilon^2\). Multiplication by \(\varepsilon\) in \(\mathbb Z[\sqrt3]\) is the recurrence \((a,b)\mapsto(2a+3b,a+2b)\). Returning its initial pair \((1,0)\) modulo \(4,5,7,17,97\) takes respectively \(4,3,8,18,16\) steps. In particular \(\varepsilon^{144}\equiv1\bmod 4d\mathcal O_F\). The period (2) is thus an integral over a finite union of quotients of the compact torus \(\mathbb C^\times/\langle\varepsilon^{288}\rangle\). This describes a finite level and a finite cover of the archimedean pieces, regardless of further unit identifications. [Exact norm and unit congruence checks](../CongruentToroidalJet.lean)

For this test section the archimedean angle drops out. Let
\[
S=\begin{pmatrix}\sqrt3&-\sqrt3\\1&1\end{pmatrix}.
\]
The two complex coordinates of the row vector are \((x,y)S\), and \(i(t)S=S\operatorname{diag}(t_+,t_-)\). The polynomial \(z_1z_2\) and its radial Gaussian are unchanged by \((z_1,z_2)\mapsto(e^{i\theta}z_1,e^{-i\theta}z_2)\). Accordingly \(E_s\) is right-invariant under \(S\operatorname{diag}(e^{i\theta},e^{-i\theta})S^{-1}\), with determinant one. This subgroup covers the argument of the torus ratio modulo the center. Each archimedean integral reduces, up to its fixed measure weight, to a real integral with ratio \(z_1/z_2=e^u\) over a period of length \(288\log\varepsilon\) on the indicated cover.

After right-translation by \(S^{-1}\) the archimedean Schwartz function is the isotropic Gaussian times \(z_1z_2\). Its \(\mathrm{SU}(2)\)-translates lie in the quadratic polynomial representation. The corresponding path in hyperbolic three-space is the translate by \(S\) of the vertical geodesic, with endpoints \(\sqrt3,-\sqrt3\). One therefore obtains (2) from finitely many closed geodesic integrals of this specific component of the Eisenstein family at the stated finite level. [Lean diagonalization identities](../CongruentToroidalJet.lean)

The nontrivial automorphism of \(F/K\) exchanges the two endpoints, with matrix \(A=\operatorname{diag}(-1,1)\) acting on the chosen row coordinate. The finite test function is invariant under that automorphism since the local choices use only \(\chi_F\) and integral units. The archimedean test function is symmetric in \(z_1,z_2\). Thus \(E_s(gA)=E_s(g)\), using \(\chi(-1)=1\) for the principal idele in the transformation of the section. By left automorphy \(E_s(i(t^\sigma))=E_s(i(t))\). In particular the scalar means of the reversed components agree. This endpoint symmetry supplies no cancellation.

## The generalized Hecke chain

Write \(D_j=[s^j]E_s\). At \(\mathfrak p=(3+2i)\) over 13 the section is spherical: the basis \(1,\sqrt3\) is integral at that prime and the local test function is the indicator of \(\mathcal O_{K,\mathfrak p}^2\). With the usual normalization by \(13^{-1/2}\) of the spherical Hecke operator \(T_{\mathfrak p}\), its eigenvalue on \(E_s\) is
\[
\lambda(s)=u\,13^{-s}+u^{-1}13^s,\qquad
u=\chi(\mathfrak p)=(-3-2i)/\sqrt{13}.
\]
Thus \(\lambda'(0)=4i\log(13)/\sqrt{13}\ne0\). Here \(3+2i\) is primary, and the quadratic twist sign at its norm is \(-1\). [Hecke character normalization](congruent-spectral-isogeny-57715.md#distribution-and-uniqueness-from-the-isogenies)

The form \(D_0\) is nonzero. Indeed the section at \(g=1\) factors into local scalar integrals, with the unramified Euler factors of \(L_K(\chi^2,1)\), finitely many nonzero local factors at the remaining places, and nonzero archimedean integrals. At the finite exceptional places the scalar subgroup of \(F_v^\times\) meets the chosen support in either all integral scalars or just units, and on the latter the character is cancelled by the test function. For nonvanishing of \(L_K(\chi^2,1)\), for \(\sigma>1\) the Euler logarithm of \(\zeta_K(\sigma)^3|L_K(\chi^2,\sigma)|^4|L_K(\chi^4,\sigma)|\) is nonnegative. At jointly unramified prime powers this is \(3+4\cos\theta+\cos(2\theta)\ge0\). At other primes the possible contribution from \(\chi^4\) has absolute value at most one, and \(\chi^2\) unramified implies \(\chi^4\) unramified. A zero of \(L_K(\chi^2,s)\) at one would then contradict the inequality on letting \(\sigma\downarrow1\), since \(\zeta_K\) has only a simple pole and \(\chi^4\) has nontrivial angular component. The constant term of \(D_0\) has a nonzero section component with inducing character \(\chi\), and the other component has inducing character \(\chi^{-1}\), distinct already at infinity.

Let \(N=T_{\mathfrak p}-\lambda(0)\). Extracting Taylor coefficients of the Hecke eigenrelation gives
\[
ND_j=\sum_{a=1}^j [s^a]\lambda(s)\,D_{j-a},\qquad
N^jD_j=\lambda'(0)^jD_0 .
\tag{3}
\]
Together with \(N^{j+1}D_j=0\), this proves that \(D_0,D_1,D_2,D_3\) span a four-dimensional space \(V\) with one generalized Hecke chain. The torus period \(\mathcal P_T\), as a function of the right translate \(g\), commutes with \(T_{\mathfrak p}\). For any nonsplit quadratic torus and any \(g\), the unfolding expresses the period as the base factor \(L_K(\chi,\tfrac12+s)\) times functions holomorphic near zero, since the twisted Hecke character still has nontrivial angular component. All such periods therefore vanish on \(D_0,D_1\); they also vanish on \(D_2,D_3\) if the base order is four.

If the base order is two, (2) gives
\[
\mathcal P_TD_2(1)
=\frac12 c_TG(0)^2 L(E_{3d},1)L''(E_d,1)\ne0.
\]
Applying (3) to the period functions gives \(N\mathcal P_TD_3=\lambda'(0)\mathcal P_TD_2\) and \(N\mathcal P_TD_2=0\), where the same operator acts on the right-translate variable. The two nonzero period functions are linearly independent, so in this case the kernel of \(\mathcal P_T\) on \(V\) is exactly \(\langle D_0,D_1\rangle\). Hence the dimension of the common toroidal kernel in \(V\) is precisely the actual complex order. [Lean checks of the Hecke chain and independence](../CongruentToroidalJet.lean)

The same construction with \(d=299\) has the same compact torus. The companion \(E_{897}\) has signed Tunnell count \(-32\) from even and odd counts 16 and 48, so its center is nonzero as well. One can use the good Gaussian prime \(5+2i\) over 29 in (3), whose unitary eigenvalue parameter has nonzero imaginary part. There the period map has rank two by the established order-two enclosure. The finite algebra of the Hecke chain and the existence of the compact orbit thus do not decide the rank for \(E_{57715}\). A proof that \(D_2\) has zero mean on the specified compact torus would give the missing exact vanishing for that curve. [Order-two control](congruent-cm-point-differences-57715.md#a-control-with-both-trace-identities-and-a-nonzero-limit)
