# The complex second derivative as a limit of algebraic points on \(X_0(32)\)

Let \(d=57715\), \(E=E_d:y^2=x^3-d^2x\), \(N=32d^2\), and \(\alpha=2\pi/\sqrt N\). Write \(f_d\) for the newform and \(H(s)=\Lambda(E,1+s)\). Exact Tunnell vanishing and the positive functional-equation sign give \(H(0)=H'(0)=0\). The following construction turns \(L''(E,1)\) into the position of the limit of an explicit sequence of algebraic points on the fixed elliptic curve \(J=X_0(32)\) with origin the infinity cusp. The limit is the identity exactly when \(E\) has complex order four. [Exact analytic alternatives](congruent-rank-four-57715.md)

## The Mellin integral from a modular primitive

For real \(t\), put \(\tau(t)=ie^t/\sqrt N\) and define

\[
g(t)=e^t f_d(\tau(t)),\qquad
U(t)=\mathcal F_d(\tau(t)),\qquad
\mathcal F_d(z)=\sum_{n\ge1}\frac{a_n(E)}n e^{2\pi i n z}.
\]

Then \(H(s)=\int_{\mathbb R} e^{st}g(t)\,dt\), \(g\) is even, and \(U'(t)=-\alpha g(t)\). Since \(U(t)\to0\) as \(t\to+\infty\) and \(\int_0^\infty g=H(0)/2=0\), one has \(U(0)=0\). Hence \(U\) is odd and decays at both ends. Integration by parts gives

\[
\alpha H''(0)=4\int_0^\infty tU(t)\,dt=L''(E,1),
\]

where the last equality uses \(H(s)=\alpha^{-1-s}\Gamma(1+s)L(E,1+s)\) and the two lower vanishing coefficients. The function \(V(t)=tU(t)\) is even and holomorphic on \(|\operatorname{Im}t|<\pi/2\). The odd reflection for \(U\) holds on this strip by the identity theorem. On any closed narrower strip, the real part of \(e^t\) on the right half is bounded below by a positive multiple of \(e^{\operatorname{Re}t}\). The Fourier series and reflection therefore give double-exponential decay as \(|\operatorname{Re}t|\to\infty\).

For \(h>0\) small, take \(M(h)=\lceil h^{-1}\log(16/(\alpha h))\rceil\). Applying the strip trapezoidal rule with half-width one to \(V\) and using evenness gives

\[
h^2\sum_{j=1}^{M(h)}jU(jh)
=\frac{\alpha H''(0)}4+O_E(e^{-2\pi/h}).
\]

For the truncation, \(|a_n(E)|\le d(n)\sqrt n\le2n\), so for \(w=\alpha e^t\ge1\) one has \(|U(t)|\le4e^{-w}\). Past the first omitted node, the positive majorant \(t e^{-\alpha e^t}\) decreases. Bounding its trapezoidal tail by the integral from \(M(h)h\), then substituting \(w=\alpha e^t\), gives \(O_E(e^{-16/h})\). This is smaller than the discretization error. [Trapezoidal strip bound, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16)

The exact aliasing formula explains the error without an extra moment hypothesis. With \(\widehat V(z)=\int_{\mathbb R}e^{zt}V(t)\,dt\), integration by parts first gives \(\int e^{zt}U(t)\,dt=\alpha H(z)/z\) by continuation through zero. Differentiating gives

\[
\widehat V(z)=\alpha\frac{zH'(z)-H(z)}{z^2},\qquad
2h^2\sum_{j\ge1}jU(jh)=\sum_{k\in\mathbb Z}\widehat V(2\pi i k/h).
\]

The \(k=0\) term is \(\alpha H''(0)/2\). The functions \(V\) and its Fourier transform decay fast enough for Poisson summation, by the same strip estimates. [Poisson summation proof of the trapezoidal estimate](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=17)

## The points and their second differences

Normalize the complex uniformization \(\exp_J:\mathbb C/\Lambda_J\to J(\mathbb C)\) by the differential \(2\pi i f_1(z)\,dz\), with \(f_1\) the weight-two form of level 32. The image of \(\mathcal F_1(z)\) is the point \([z]\in X_0(32)(\mathbb C)\) in these coordinates. Set \(L_1=L(E_1,1)\), \(E_1:y^2=x^3-x\). The level-32 cusp recurrence has values \(\mathcal F_1(a/b)\in L_1\mathbb Z[i]\) at every rational cusp. The periods of the holomorphic differential are differences of primitive values under elements of \(\Gamma_0(32)\). Evaluating such a difference at the infinity cusp shows \(\Lambda_J\subseteq L_1\mathbb Z[i]\). This controls the possible imaginary periods without using a Manin constant for \(E_d\). [Level-32 cusp recurrence](congruent-cyclotomic-jet-57715.md)

For \(\chi(v)=(v/d)\), define a point of \(J\) at each node by

\[
P(t)=\sum_{v\bmod d}[\chi(v)]\, [\tau(t)+v/d].
\]

Square brackets around an integer mean multiplication on \(J\). When \(e^t\) is rational each summand is a CM point, so \(P(t)\) is algebraic. The quadratic Gauss identity for the Fourier primitive gives the exact lift \(i\sqrt d\,U(t)\) of \(P(t)\) in the above uniformization. The imaginary sign agrees with complex conjugation on the sum, since \(v\mapsto-v\) negates \(\chi(v)\). In particular \(P(0)=O\). [Quadratic twisting of the primitive](congruent-cyclotomic-jet-57715.md)

Fix \(L=2d\), \(k=100000\), \(A=kL\), and take positive integers \(q\equiv1\bmod L\) tending to infinity. Set \(h_q=\log(1+A/q)\),

\[
Q_q=\sum_{j=1}^{M(h_q)}[j]P(jh_q),\qquad
R_q=Q_{q+2L}-[2]Q_{q+L}+Q_q.
\]

The lifts for \(Q_q\) just obtained are explicit. In imaginary coordinates they are

\[
\frac{\sqrt d\,L''(E,1)}4 h_q^{-2}
+O_E(h_q^{-2}e^{-2\pi/h_q}).
\]

The analytic Taylor expansion at \(x=0\) gives
\(1/\log(1+x)^2=x^{-2}+x^{-1}+1/12+O(x^2)\).
The remainder has the form \(x^2\) times an analytic function at zero. Thus the quadratic, linear, and constant parts of \(h_q^{-2}\) are \(q^2/A^2+q/A+1/12\). The second difference with step \(L\) is \(2L^2/A^2\) on the polynomial, and \(O_{A,L}(q^{-4})\) on its remainder, by integrating its second derivative over two step intervals. The exponentially small errors tend to zero after differencing. This proves the point limit

\[
R_q \longrightarrow
\exp_J\!\left(i\,\frac{\sqrt d\,L''(E,1)}{2k^2}\right).
\]

The displayed argument of \(\exp_J\) has absolute value below the length of every nonzero period. Indeed the bound \(|U(t)|\le2/(e^{\alpha e^t}-1)\le2e^{-t}/\alpha\) gives \(|L''(E,1)|\le8/\alpha<480000\). Also \(\sqrt d<241\). To bound \(L_1\) below, use \(f_1(it)=e^{-2\pi t}\prod_{n\ge1}(1-e^{-8\pi nt})^2(1-e^{-16\pi nt})^2\). For \(t\ge1/2\) the product is greater than \(1/2\), by the inequality \(\prod(1-x_i)\ge1-\sum x_i\) and the two geometric sums with first terms at most \(2^{-4}\) and \(2^{-8}\). The even Fricke integral then gives \(L_1>e^{-\pi}>1/32\), while \(241\cdot480000/(2k^2)<1/32\). Consequently

\[
\boxed{\ \operatorname{ord}_{s=1}L(E,s)=4\quad\Longleftrightarrow\quad R_q\longrightarrow O\text{ on }J(\mathbb C).\ }
\]

If \(L''(E,1)=0\), the error estimate also gives exponential convergence to \(O\) in an analytic coordinate. If \(L''(E,1)\ne0\), the limit stays a positive distance from \(O\). The bound prevents an unrelated nonzero derivative from disappearing modulo the period lattice. Lean verifies the polynomial second difference, passage of a vanishing scalar error to the limit, and injectivity at zero within this range. [Lean certificate](../MellinCMPointDifference.lean) · [Level-32 eta product](https://emis.de/ft/24022#page=2)

## Exact fields of definition for the nodes

Let \(F=\mathbb Q(\sqrt{-2})\), and write \(H_c\) for its ring class field of conductor \(c\). For a single node write \(e^t=a/b\) in lowest terms. In the prescribed meshes, \(a,b\) are odd and prime to \(d\). For \(z=\tau(t)+v/d\) the source point of the cyclic 32-isogeny has

\[
z=\frac{8vb+a\sqrt{-2}}{8db}.
\]

In the integral quadratic equation for \(z\), the three coefficients have gcd \(2g_v\), where \(g_v=\gcd(d,a^2+32v^2b^2)\). At 2 the constant coefficient has valuation one. At primes dividing \(b\) it is a unit. At a prime dividing \(d\), if \(v\) is a unit the linear coefficient has valuation one, and if \(v\) is zero modulo that prime the constant coefficient is a unit. The resulting primitive discriminant is \(-8(4dab/g_v)^2\). The target \(32z=(32vb+4a\sqrt{-2})/(db)\) has coefficient gcd \(g_v\) and the same primitive discriminant. Thus both lattices in the cyclic isogeny have endomorphism order of conductor \(c_v=4dab/g_v\). Simultaneous multiplication of the two lattices by the finite ideles is the CM reciprocity action. The units of this order preserve both lattices, so the isogeny point on \(X_0(32)\) is defined over \(H_{c_v}\). Its source \(j\)-invariant generates \(H_{c_v}\) over \(F\). [Main theorem of CM for lattices and torsion](https://jmilne.org/math/xnotes/svi.pdf#page=106)

The correction \(g_v\) can use only 17 and 97, since \(F\) is inert at 5 and 7. Among the \(36864\) nonzero character weights, the counts for \(g_v=1,17,97,17\cdot97\) are \(31584,4512,672,96\), respectively. The local condition at a split prime has exactly two nonzero solutions by scaling \(v\) by \(b/a\). At each inert prime all nonzero residues remain available. Combining the four local counts gives the displayed numbers. The signed total of \(\chi(v)\) in each of the four groups is zero by summation over the independent residue at 5. [Lean discriminant and local counts](../MellinCMPointDifference.lean)

For \(Q_q\), one can take the common field \(H_{4d(q(q+A))^{M(h_q)}}\) since \(\gcd(q,q+A)=1\) in the chosen progression. The three fields for a difference embed in the ring class field for the least common multiple of those conductors.

## The trace to the CM field also vanishes

Write \(z_v=\tau(t)+v/d\) and use the lattice pair \(\mathbb Z+\mathbb Z z_v\subset\frac1{32}\mathbb Z+\mathbb Z z_v\). The points \(z_v\) and \(z_{-v}=-\overline{z_v}\) are conjugate over \(F\) in \(H_{c_v}\). To see this, at 2 their difference \(2v/d\) is integral, so both local lattice pairs are identical. At odd primes the two lattices in each pair agree locally since 32 is a unit. The two source lattices have the same order, and each is a proper invertible ideal of that quadratic order up to scale, by its primitive quadratic form. They are therefore scalar multiples locally at every odd prime. Choose these scalars and choose 1 at 2, with a unit at almost all primes. This idele carries both local lattices of \(z_v\) to those of \(z_{-v}\), and CM reciprocity gives the claimed orbit identity. [CM reciprocity on marked lattices](https://jmilne.org/math/xnotes/svi.pdf#page=106)

In \(H_{c_v}/F\) the two points have the same trace, and the equality persists in every common larger ring class field by transitivity. Their \(\chi\)-weights are opposite. Pairing all \(v\) and \(-v\) therefore kills the trace to \(F\) of \(P(t)\), \(Q_q\), and \(R_q\) exactly at every mesh. This trace cancellation leaves open the convergence of \(R_q\) at the chosen complex embedding.

There are also two separate involutions. Let \(\ell=5\) or 7, put \(s=\sqrt{-2}\), and let \(\sigma_\ell\) be the local Artin class of the idele with component \(s\) at \(\ell\) and 1 elsewhere. Its square has component \(-2\), a rational unit, so it acts as an involution. Both entries of the marked lattice pair agree locally at \(\ell\), since 32 is a unit there. Multiplying a source lattice by \(d\) identifies it with the inverse image of the line \(v+\lambda s\) in \(\mathcal O_F/\ell\), where \(\lambda=a/(8b)\) is a unit. Multiplication by \(s\) gives the line \(-2\lambda+vs\). For \(v\ne0\bmod\ell\) this is the same line as \(v'+\lambda s\) with \(v'=-2\lambda^2/v\bmod\ell\). Take \(v'\equiv v\) at the other primes of \(d\) by the Chinese remainder theorem. At every prime other than \(\ell\) the resulting change in the argument \(v/d\) is integral, leaving both lattices unchanged. It follows by reciprocity that \(\sigma_\ell\) permutes the nonzero-weight marked points by this formula. Since \(-2\) is a nonsquare at \(\ell\), the local \(\chi_\ell\)-sign reverses. Thus

\[
\sigma_5P(t)=-P(t),\qquad \sigma_7P(t)=-P(t).
\]

The ideles are fixed across all mesh levels, so the same holds for \(Q_q\) and \(R_q\). Each point has zero trace to the fixed field of either involution. It also has zero trace to the ring class field obtained by removing either inert prime from the common conductor, since the local idele is trivial there. The product \(\sigma_5\sigma_7\) fixes the points. [Lean verification of the quadratic weight under inversion](../MellinCMPointDifference.lean)

## A control with both trace identities and a nonzero limit

Take \(d=299=13\cdot23\), also \(3\bmod8\), with both factors inert in \(F=\mathbb Q(\sqrt{-2})\). The same construction has the two involutions with eigenvalue \(-1\) and the same trace cancellations. Exact enumeration gives Tunnell counts \(48,96\), so the lower Taylor coefficients vanish. An independent directed Fourier enclosure gives \(31.30<L''(E_{299},1)<31.42\), so this curve has complex order two. The same sufficiently large \(k\) keeps the limiting lift inside the first period, and the limit on \(J\) is nonzero. For a numerical check on the normalization, the second differences of the imaginary lifts for \(k=1\) at progression indices \(5,10,20,40\) were approximately \(271.1294,271.1312,271.13138,271.13140\). They approach the predicted lift \(\sqrt{299}\,L''(E_{299},1)/2\). The directed interval proves nonvanishing independently of these four floating-point samples. [Control calculation](mellin-cm-point-difference-299-control.log) · [Directed Fourier enclosure](../mellin_congruent_57715.py)

The [auxiliary-prime trace calculation](congruent-cm-mesh-traces-57715.md) gives the exact base-field traces and height identity for a more restricted mesh. It also proves its differences have infinite order for all sufficiently large progression indices.

## Extension to other Taylor coefficients

Let \(E/\mathbb Q\) be any rational elliptic curve with \(L(E,1)=0\), let \(\Phi:X_0(N)\to E\) be a rational modular parametrization sending the infinity cusp to \(O\), and let its pullback of the chosen invariant differential be \(c_\Phi\,2\pi i f_E(z)\,dz\). For every integer \(r\ge1\), use both positive and negative nodes and define

\[
Q_{r,q}=\sum_{j=-M(h_q)}^{M(h_q)}
        [j^{r-1}]\,\Phi(ie^{j h_q}/\sqrt N),
\qquad 0^0=1.
\]

These are still algebraic points. The signed Fricke relation and the vanishing total Mellin mass ensure double-exponential decay of \(U\) at both ends. Integration by parts on the full line gives \(r\int_{\mathbb R}t^{r-1}U(t)\,dt=\alpha H^{(r)}(0)\). Its trapezoidal sum therefore gives a lift

\[
u(Q_{r,q})=\frac{c_\Phi\alpha}{r}H^{(r)}(0)h_q^{-r}
+O_{E,r}(h_q^{-r}e^{-2\pi/h_q}).
\]

For fixed \(A\), the Laurent expansion of \(h_q^{-r}\) is a polynomial in \(q\) of degree \(r\) with leading coefficient \(A^{-r}\), plus \(O(q^{-1})\). This follows by expanding \((x/\log(1+x))^r\) at zero. The \(r\)-th forward difference with step \(L\) cancels all lower polynomial terms and gives \(r!(L/A)^r\) for the leading term. Thus for \(A=kL\) the group differences tend to the uniformization of \(c_\Phi\alpha(r-1)!H^{(r)}(0)/k^r\). The derivative vanishes if and only if these point differences converge to the identity for every positive integer \(k\), because a nonzero scalar divided by \(k^r\) eventually lies strictly inside the shortest nonzero period. This reformulates the higher Taylor-coefficient conditions for general rational curves in terms of limits of algebraic points. It uses the actual moment, so bounds on arbitrary averages of Galois conjugates do not replace bounds in the specified complex embedding. [Modular parametrization by the Eichler integral](https://arxiv.org/abs/2003.01675)
