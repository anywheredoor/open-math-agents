# Relative Fourier modes of the quartic theta test

Use \(E=E_d:y^2=x^3-d^2x\) at \(d=57715\), \(K=\mathbb Q(i)\), \(F=\mathbb Q(\zeta_{12})=K(\sqrt3)\), and the quartic theta sum \(\Theta(t,u)\) from the [norm-one cocycle](congruent-toroidal-cocycle-57715.md#a-poisson-regularization-on-the-same-unit-interval). Write \(\varepsilon=2+\sqrt3\), \(\ell=\log\varepsilon\), \(C=24d^2\), \(t_0=C^{-1/2}\), and \(\xi=\overline{\psi\circ N_{F/K}}/\mathrm N_{F/\mathbb Q}\). Its zero Fourier mode is exactly a convolution of the two rational Mellin kernels. The other modes are twisted Hecke \(L\)-functions over \(F\). A single prime over 37 gives an effective projection onto the zero mode and an equivalent analytic difference equation for the remaining complex vanishing.

## Short period and the full Fourier expansion

For \(x\in\mathcal O_F\), write \(z_\pm=x_\pm\) for its two complex embeddings over the chosen embedding of \(K\), and \(Q(x)=z_+z_-\). The coefficient of \(x\) in \(\Theta\), namely \(w(x)\overline{Q(x)}\), is invariant under all units: for \(x\) prime to the modulus it equals \(\xi((x))|Q(x)|^2\), and both factors depend only on the ideal. The unit \(a=1-\zeta_{12}\) has
\[
|a_+|^2=\varepsilon^{-1},\qquad |a_-|^2=\varepsilon .
\]
Multiplication by it changes the angle \(u\) by \(-\ell\) in the summand. Thus \(\ell\) is already a period of \(\Theta\), even though the preceding cocycle evaluation used a larger congruence unit. The subgroup \(\langle a\rangle\) has index 12 in \(\mathcal O_F^\times\) by the unit calculation there. The relative field involution makes \(\Theta(t,u)\) even.

For \(m\in\mathbb Z\), put \(\tau_m=2\pi m/\ell\) and
\[
\Theta_m(t)=\frac1\ell\int_0^\ell\Theta(t,u)e^{-i\tau_m u}\,du.
\]
Define an unramified-at-finite-places unitary Hecke character by
\[
\eta_m((x))=\exp\!\left(i\tau_m\log\frac{|z_+|}{|z_-|}\right).
\]
It is well-defined on ideals because the class number of \(F\) is one and changing a generator by \(a\) changes the logarithm by \(-\ell\), while roots of unity leave it unchanged. At infinity its defining idelic character is the inverse of this relative phase. If \(\sigma\) is the nontrivial element of \(F/K\), then \(\eta_m^\sigma=\eta_m^{-1}\). The character \(\eta_m^2\) is nontrivial for \(m\ne0\), as is evident from its continuous infinity type.

Unfold the \(\langle a\rangle\)-orbits in the \(u\)-integral. The shift \(v=u+\log(|z_+|/|z_-|)\) turns the Gaussian into \(\exp(-2\pi t|Q(x)|\cosh v)\) and produces the character \(\eta_m((x))\) in the phase. The integral over \(v\in\mathbb R\) is \(2K_{i\tau_m}(2\pi t|Q(x)|)\). The orbit index 12 therefore gives
\[
\Theta_m(t)=\frac{24}{\ell}\!
\sum_{\substack{\mathfrak a\subset\mathcal O_F\\(\mathfrak a,2d)=1}}
  \xi(\mathfrak a)\,\eta_m(\mathfrak a)\,\mathrm N\mathfrak a\,
  K_{i\tau_m}(2\pi t\sqrt{\mathrm N\mathfrak a}).
\tag{1}
\]
With \(t_\pm=te^{\pm v}\) the two gamma integrals, together with the Jacobian \(d^\times t_+\,d^\times t_-=2d^\times t\,dv\), give
\[
\ell\int_0^\infty t^{2+2s}\Theta_m(t)\,\frac{dt}{t}
=6\pi^{-2-2s}
 \Gamma(1+s-i\tau_m/2)\Gamma(1+s+i\tau_m/2)
 L_F(\xi\eta_m,s).
\tag{2}
\]
These computations start in absolute convergence. The Poisson bounds give entire continuation of the Mellin integral. Its reflection after multiplication by \(C^{1+s}\) is even for every \(m\), since the pointwise reflection sends \(u\) to \(-u\) and \(\Theta_{-m}=\Theta_m\). For \(m\ne0\) the automorphic induction to \(K\) of the unitary character \(\xi\,\mathrm N_F^{1/2}\eta_m\) is cuspidal, by noninvariance under \(\sigma\). At \(m=0\) the character is a norm pullback, and induction is the sum of the two rational CM factors already used. Since the gamma factors are finite and nonzero in a right half-plane and the Euler product is nonzero there, (2) also shows that no \(\Theta_m\) is identically zero. In particular \(\ell\) is the least positive common period of the family \(u\mapsto\Theta(t,u)\). [Bessel integral](https://dlmf.nist.gov/10.32.E9) · [Quadratic automorphic induction and its cuspidality criterion](https://arxiv.org/pdf/1309.3190#page=33)

## The zero mode is a convolution

Put \(g_j(v)=e^v f_j(ie^v/\sqrt{N_j})\), where \(j=d,3d\), \(N_j=32j^2\), and \(f_j\) is the corresponding Fourier newform. Its bilateral Laplace transform is the completed elliptic \(L\)-function at \(1+s\). Substituting \(t=t_0 e^v\) in (2) at \(m=0\) gives
\[
e^{2v}\Theta_0(t_0e^v)=\frac{12}{\ell}(g_d*g_{3d})(2v).
\tag{3}
\]
Indeed the product of the two completed elliptic functions equals \(C^{1+s}\) times the two gamma factors and the \(L\)-function in (2), with its \(\pi^{-2-2s}\) included. The change of variable \(x=2v\) contributes a factor two in (3). Rapid decay gives uniqueness by Fourier inversion. In particular the second moment of the zero mode supplies the same analytic data as the original rational Mellin kernels. The lower moments vanish by the exact central zero and the even functional equations. If
\[
J(u)=\int_0^\infty t^2\log^2(t/t_0)\Theta(t,u)\,\frac{dt}{t},
\]
then its mean is
\[
\widehat J(0)=\frac{3}{2\pi^2\ell}\,L(E_{3d},1)L''(E_d,1).
\tag{4}
\]
This follows by differentiating (2) and using the two lower moments to change the logarithmic origin.

There is a finite sampling obstruction for \(\Theta_0(t)\). In its unit ideal term,
\[
\Theta_0(t)=\frac{12}{\ell}\int_{\mathbb R}
 e^{-2\pi t\cosh u}\,du+O_d(e^{-2\pi\sqrt2\,t})
\sim \frac{12}{\ell}\,t^{-1/2}e^{-2\pi t}.
\]
The error is uniform when averaging, since \(e^u|z_+|^2+e^{-u}|z_-|^2\ge2|Q(x)|\ge2\sqrt2\) for a nonunit, and the remaining Gaussian at \(t=1\) is uniformly summable on the compact interval. At a fixed angle congruent to zero modulo \(\ell\), any fixed angle derivative has a leading term that is a polynomial in \(t\) times \(e^{-2\pi t}\), from the roots of unity. At a fixed angle outside that set the exponent of every unit is strictly larger than \(2\pi t\), and the nonunit terms have the same uniform gap as above. Consequently no constant-coefficient combination of finitely many fixed samples and fixed angle derivatives reproduces the mean for all \(t>0\). The mean has the fractional power \(t^{-1/2}\) from the continuous integral at its minimum.

## One prime separates the zero mode

Take \(\mathfrak p=(6+i)\) over 37, good for both \(d=57715\) and the order-two control \(d=299\). The element
\[
b=3+(1+i)\zeta_{12}
\]
has \(Q(b)=6+i\), and its complex absolute squares are \(8\pm3\sqrt3\). Thus \(\mathfrak p\) splits in \(F\) as the distinct primes \(\mathfrak P=(b)\) and \(\sigma\mathfrak P\), each of norm 37. Put \(r=\frac12\log R\), where \(R=(8+3\sqrt3)/(8-3\sqrt3)\), and \(\theta=r/\ell\). The number \(\theta\) is irrational: a rational relation would make a positive power of \(R\) a unit, hence \(R\) an algebraic integer, whereas its trace is \(182/37\). With the normalization of the Hecke operator by \(37^{-1/2}\), the eigenvalue at \(\mathfrak p\) for the unitary induction of the \(m\)-th mode is
\[
2\frac{\overline{\psi(\mathfrak p)}}{\sqrt{37}}\cos(2\pi m\theta).
\]
The split-prime parameters are the two local character values at \(\mathfrak P,\sigma\mathfrak P\). Since \(\theta\) is irrational, no pair of indices with distinct absolute values has the same eigenvalue. In particular the zero mode is the unique mode with eigenvalue \(2\overline{\psi(\mathfrak p)}/\sqrt{37}\). [Lean checks of the prime and trace calculations](../CongruentToroidalJet.lean)

This operator has an exact counterpart on lattice sums. Let \(S\) translate \(u\) by \(r\), \(\mathcal A=(S+S^{-1})/2\), and \(\nu=\overline{\psi(\mathfrak p)}\). Let \(\Theta^{(\mathfrak p)}\) denote the sum with \(x\) in neither \(\mathfrak P\) nor \(\sigma\mathfrak P\). Multiplication by \(b\) gives the factors \(\nu\), \(t\mapsto\sqrt{37}\,t\), \(u\mapsto u+r\); multiplication by \(\sigma b\) gives the opposite shift. Inclusion and exclusion give exactly
\[
\Theta^{(\mathfrak p)}(t,u)=\Theta(t,u)
-2\nu\,\mathcal A\Theta(\sqrt{37}\,t,u)
+\nu^2\Theta(37t,u).
\tag{5}
\]
More generally, let \(\Theta_j\) be the lattice sum with \(v_{\mathfrak p}(Q(x))=j\). Since those valuations are sums of the two valuations in \(F\), separating the two factors gives
\[
\nu^{-j}\Theta_j(37^{-j/2}t,u)=
 \sum_{a=0}^j S^{\,2a-j}\Theta^{(\mathfrak p)}(t,u)
 =U_j(\mathcal A)\Theta^{(\mathfrak p)}(t,u),
\tag{6}
\]
where \(U_j\) is the Chebyshev polynomial of the second kind. The last identity follows from the recurrence with initial values \(1,S+S^{-1}\). In particular
\[
\mathcal A^n\Theta^{(\mathfrak p)}(t,0)=2^{-n}
\sum_{k=0}^{\lfloor n/2\rfloor}
 \left(\binom nk-\binom n{k-1}\right)
 \nu^{-(n-2k)}\Theta_{n-2k}(37^{-(n-2k)/2}t,0).
\tag{7}
\]
Expanding \((S+S^{-1})^n\) and collecting the symmetric sums proves (7), with \(\binom n{-1}=0\). This expresses the projection sequence by exact finite combinations of valuation strata. On the zero mode, the Mellin transform of the depleted sum differs by the nonvanishing Euler polynomial \((1-(\nu/37)37^{-s})^2\) near \(s=0\). Its second-moment test is equivalent to (4).

## Analytic inversion of the difference operator

For \(m\ge1\) choose the integer \(k\) nearest to \(2m\theta\), and set \(z=m\log R-k\ell\), so \(|z|\le\ell/2<1\). The algebraic number \(37^m(R^m-\varepsilon^k)\) is a nonzero algebraic integer. Taking its real-quadratic norm gives
\[
37^{-2m}\le |(R^m-\varepsilon^k)(R^{-m}-\varepsilon^{-k})|
=e^z+e^{-z}-2\le e|z|^2 .
\]
Since \(e<4\) and \(\ell<2\), the distance of \(2m\theta\) to \(\mathbb Z\) is at least \(37^{-m}/4\). The inequality \(1-\cos(\pi v)\ge2v^2\) on \(0\le v\le1/2\) yields
\[
|\cos(2\pi m\theta)|\le1-\tfrac18\,37^{-2m}.
\tag{8}
\]
There is no uniform gap independent of \(m\); the point of (8) is that it can be combined with analyticity in \(u\).

For any \(0<\rho<\pi/2\) the theta sum and the moment \(J\) are analytic in \(|\operatorname{Im}u|<\rho\), with Fourier decay \(O_{d,\rho}(e^{-2\pi\rho|m|/\ell})\) for \(J\). At large \(t\) the real part of the Gaussian's quadratic form is positive uniformly on the closed strip. At small \(t\) the pointwise Poisson identity extends analytically in \(u\) and gives the corresponding uniform decay. The same bounds hold for the finite combination (5) after the fixed rescalings of \(t\). In particular the sum (7), integrated against \(t^2\log^2(t/t_0)\,dt/t\), converges to the corresponding depleted zero-mode moment. Splitting at \(|m|=\lfloor(\log n)/(4\log37)\rfloor\) gives error \(O_{d,\rho}(n^{-\pi\rho/(2\ell\log37)})\) by (8) and exponential decay of the remaining modes.

The elementary inequality \(\pi^2>2\ell\log37\) leaves room to choose \(\rho<\pi/2\) with \(2\pi\rho/\ell>2\log37\). For example, \(\ell<4/3\), \(\log37<11/3\) follow by lower Taylor sums for the exponential and \(\sqrt3<7/4\); \(\pi>3.14\) then suffices. In the convergence estimate one can also split at \(\lfloor(1-\delta)(\log n)/(2\log37)\rfloor\), for any fixed \(0<\delta<1\). The low modes are \(O(e^{-n^\delta/8})\) and the tail is \(O(n^{-(1-\delta)\pi\rho/(\ell\log37)})\). For the indicated \(\rho\) one may choose \(\delta\) so the errors are uniformly summable on the real axis. Equations (4) and (8) give an equivalent difference equation:
\[
L''(E_d,1)=0
\quad\Longleftrightarrow\quad
J=G-\mathcal A G\ \text{for some real-periodic function \(G\)
analytic in a strip around the real axis}.
\tag{9}
\]
The forward implication uses the Fourier solution \(\widehat G(0)=0\), \(\widehat G(m)=\widehat J(m)/(1-\cos(2\pi m\theta))\) for \(m\ne0\). The decay after division still gives a strip of positive width. The reverse implication follows by averaging the equation over a period. Thus a direct arithmetic identity for this periodic difference would suffice, and (5)–(7) give exact lattice operators with which to test it. The same operator for \(d=299\) has a nonzero limiting moment, so the required identity must use additional information specific to the rank-four curve. [Order-two control](congruent-toroidal-jet-57715.md#the-generalized-hecke-chain)

One can equivalently test boundedness of the partial sums \(\sum_{j=0}^{n-1}\mathcal A^j J(u)\) at any single angle. Subtract the mean from \(J\) and solve the difference equation for the resulting zero-mean function using the same Fourier division. The partial sums are \(n\widehat J(0)+G(u)-\mathcal A^nG(u)\), with a uniformly bounded second term. For the depleted test the analogue has the nonzero Euler multiplier from (7). It can be tested directly on the integrated valuation-stratum formula in that equation. [Lean verification of the strip margin](../CongruentToroidalJet.lean)
