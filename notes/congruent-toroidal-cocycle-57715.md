# Differential forms and a norm-one cocycle for the central derivative

The [relative Fourier calculation](congruent-relative-theta-fourier-57715.md) gives a shorter unit period, identifies the mean with the rational Mellin convolution and extracts it by a prime over 37.

Let \(E=E_{57715}\), \(d=57715\), \(K=\mathbb Q(i)\) and \(F=K(\sqrt3)\). The [toroidal Eisenstein construction](congruent-toroidal-jet-57715.md) expresses the second derivative of \(L(E,s)\) as a compact geodesic period of the second Taylor coefficient of an Eisenstein family. Two descriptions sharpen the scope of that period. Its second differential form cannot be made closed using the lower coefficients. A separate rational cocycle gives the same test at a single relative unit, with an exact formula for its weighted lattice evaluation.

## The differential of the geodesic form

At the complex place, right translate the section as in the toroidal construction to obtain the isotropic Gaussian times the quadratic polynomial \(XY\). Using all three quadratic polynomials identifies the \(\mathrm{SU}(2)\)-type with complexified tangent vectors in hyperbolic three-space. The polynomial \(XY\) is the weight-zero vector for the diagonal rotation group and corresponds to the vertical unit vector. Thus the toroidal period is, up to a fixed constant, the integral of a complex 1-form \(\omega_s\) over the oriented geodesic components. Explicitly, at the archimedean frame \(g_\infty=S\,\operatorname{diag}(e^{u/2},e^{-u/2})\), the form on the unit tangent to that geodesic evaluates the middle quadratic component, which is the original scalar at \(S\,\operatorname{diag}(e^{u/2},e^{-u/2})S^{-1}\).

Use coordinates \(w=x+iy,\ r>0\), metric \(r^{-2}(dx^2+dy^2+dr^2)\), and orientation \(dx\wedge dy\wedge dr\). The unipotent-invariant archimedean section is described in the frame \(n(w)\operatorname{diag}(r^{1/2},r^{-1/2})\). The value at the base point on the quadratic polynomials is supported on \(Y^2\), as the row \((0,1)\) evaluates only that coefficient. The diagonal element \(\operatorname{diag}(e^{i\theta},e^{-i\theta})\) acts on \(Y^2\) by \(e^{-2i\theta}\). The corresponding tangent eigenvector is proportional to \(e_x+i e_y\) because the action on the horizontal real plane is rotation by \(2\theta\). The covector supported on that eigenvector is \(dx-i\,dy\) at the base point. Normalized induction gives the factor \(r^{1+2s}\) in the orthonormal frame. The seed 1-form is therefore a scalar independent of \(x,y,r\) times
\[
\beta_s=r^{2s}(dx-i\,dy).
\]
A direct calculation of its derivative and metric star gives
\[
\begin{aligned}
*\beta_s&=r^{2s-1}(dy\wedge dr-i\,dr\wedge dx),\\
d\beta_s&=2is\,*\beta_s,\qquad d(*\beta_s)=0 .
\end{aligned}
\]
The Eisenstein sum uses isometric translates of this seed, with coefficients determined at the finite places. The identities hold termwise in absolute convergence and continue to the regular family near zero. The first derivatives of the seed on compact \(s\)-sets are bounded by a fixed multiple of the pointwise norm of the seed in the orthonormal frame, so differentiating the sum on compact subsets in the convergence region is legitimate. After continuing, the identities give
\[
d\omega_j=2i\,*\omega_{j-1}\quad(j\ge1),\qquad
d\omega_0=0,\qquad d(*\omega_j)=0,
\qquad \omega_j=[s^j]\omega_s .
\]
The nonzero zeroth Eisenstein form gives \(\omega_0\ne0\), so \(\omega_1\) is nonclosed. For any scalars \(b,c\), the form \(\omega_2+b\omega_1+c\omega_0\) is nonclosed as well: closedness would force \(\omega_1+b\omega_0=0\) by injectivity of the star, which contradicts \(d\omega_1=2i*\omega_0\). Hence the second geodesic period does not descend to ordinary scalar de Rham cohomology by a correction involving the first two coefficients. If a geodesic combination \(\gamma\) bounds a two-chain \(C\), Stokes gives \(\int_\gamma\omega_2=2i\int_C *\omega_1\). The latter still requires the first derivative form on the surface. [Classical weight-two Eisenstein differential forms](https://aif.centre-mersenne.org/item/10.5802/aif.3671.pdf#page=37) · [Lean check of the closure obstruction](../CongruentToroidalJet.lean)

## The integral basis and one unit

Put \(\zeta=(\sqrt3+i)/2=\zeta_{12}\). The ring \(\mathcal O_F=\mathbb Z[\zeta]\) is free over \(\mathbb Z[i]\) on \(1,\zeta\), with \(\zeta^2=i\zeta+1\). In these row coordinates the relative norm and the multiplication matrix for \(\varepsilon=2+\sqrt3\) are
\[
Q(x,y)=x^2+i xy-y^2,\qquad
U=\begin{pmatrix}2-i&2\\2&2+i\end{pmatrix},\qquad \det U=1.
\]
For the modulus \(c=4d\), put \(H=144,\ A=U^H\), \(V=\langle\varepsilon^H\rangle\). The unit congruence in the toroidal calculation gives \(A\equiv I\bmod c\). Its two column eigenvectors are \(e_\pm=(1,\zeta_\pm)^{\mathsf T}\), where \(\zeta_\pm=(\pm\sqrt3+i)/2\), with eigenvalues \(\varepsilon^{\pm H}\). Thus \(Q(x)=(xe_+)(xe_-)\) and \(\det(e_-,e_+)=\sqrt3\). [Lean norm and congruence checks](../CongruentToroidalJet.lean)

The exact index \([\mathcal O_F^\times:V]\) is \(3456\). Indeed let \(F^+=\mathbb Q(\sqrt3)\). Its group of totally positive units is generated by \(\varepsilon\), the smallest solution greater than one to the positive Pell equation \(a^2-3b^2=1\). The unit \(1-\zeta\) has \(F/F^+\) norm \(2-\sqrt3=\varepsilon^{-1}\), so the norm on units is onto that positive unit group. Its kernel consists of roots of unity by Kronecker's theorem, and has order 12 in \(F=\mathbb Q(\zeta_{12})\). The norm of \(\varepsilon^H\) to \(F^+\) is \(\varepsilon^{2H}\), giving the index \(12\cdot2H\).

## An explicit rational cocycle and its telescoping evaluation

For a nonzero row \(x\) and columns \(v,w\) whose pairings with \(x\) are nonzero, put
\[
f_x(v,w)=\frac{\det(v,w)}{(xv)(xw)}.
\]
It obeys \(f_x(v,w)+f_x(w,z)=f_x(v,z)\) wherever defined. Let \(\psi_A(x)\) be \(f_x(v,w)\), taking \(v\) to be the first column of \(I\) with nonzero pairing with \(x\), and \(w\) the first such column of \(A\). This is the degree-one rational Eisenstein cocycle evaluated at \((I,A)\), with the convention that the determinant comes before the two linear denominators. For a lattice coset \(r+c\mathcal O_F\), with \(r\) a unit modulo \(c\), define for \(\operatorname{Re}s>1/2\)
\[
\Psi_s(A;r)=\sum_{x\in r+c\mathcal O_F}\psi_A(x)\,|Q(x)|^{-2s}.
\]
Here \(x\) denotes the coordinate row of the element of \(F\), and \(Q(x)\ne0\) for every term. This is the rank-two instance of the cocycle with norm convergence factor and constant polynomial. We use the following direct computation on the relative cyclic subgroup, so the analytic continuation of this evaluation does not require a claim about continuation of every cocycle value on the full arithmetic group. [Flórez–Karabulut–Wong, rational cocycle and the norm factor](https://arxiv.org/pdf/1611.08565#page=9)

In each \(V\)-orbit, pick a row \(x\) and let \(v_j\) be the first column of \(A^j\) paired nontrivially by \(x\). Because \(\det A=1\), the summand at \(xA^j\) uses \(f_x(v_j,v_{j+1})\). With \(e_+\) as third column the rational identity telescopes:
\[
\sum_{j=-n}^n f_x(v_j,v_{j+1})
= f_x(v_{-n},e_+)-f_x(v_{n+1},e_+)
\longrightarrow \frac{\sqrt3}{Q(x)} .
\]
The projective limits of \(v_j\) are \(e_+\) as \(j\to+\infty\) and \(e_-\) as \(j\to-\infty\). Both original coordinate columns have nonzero projections on both eigenlines, and \(xe_\pm\ne0\) because \(x\in K^2\) represents a nonzero element of \(F\). Selecting the first nonzero pairing covers all exceptions to using the first column without changing the limits. Since \(Q(xA^j)=Q(x)\), this gives
\[
\Psi_s(A;r)=\sqrt3\!\sum_{x\in (r+c\mathcal O_F)/V}
   \frac{|Q(x)|^{-2s}}{Q(x)} .
\tag{1}
\]

The absolute convergence domain in this fixed lattice computation is exactly \(\operatorname{Re}s>1/2\). For the upper bound, choose each \(V\)-orbit representative with \(1\le |xe_+|/|xe_-|<\varepsilon^{2H}\). On a dyadic shell \(|Q(x)|^{1/2}\asymp R\), both eigen-coordinates and \(\|x\|\) are comparable with \(R\). For all \(|j|\) beyond a fixed bound, both column pairings determining the cocycle at \(xA^j\) are bounded below by a constant times \(R\varepsilon^{H|j|}\). The finitely many column pairs involved have nonzero projections on both eigenlines, so the dominant term gives this bound uniformly. The absolute cocycle contributions for these \(j\) sum to \(O(R^{-2})\) per row. There are \(O(R^4)\) possible rows on the balanced shell. For the bounded \(j\), each column selection either has determinant zero or maps the row injectively to two Gaussian integers of size \(O(R)\). The sum of the absolute reciprocals of their products is \(O(R^2)\), since the sum of \(|z|^{-1}\) over \(0<|z|\le CR\) in \(\mathbb Z[i]\) is \(O(R)\). Including the norm factor gives shell bound \(O(R^{2-4\operatorname{Re}s})\). For the lower bound, restrict the original coset to the dilation of a fixed open subset of an annulus on which both first-column pairings and \(Q\) are bounded away from zero. Such a subset exists because these are nonzero polynomials and the first columns of \(I,A\) are independent. There are \(\gg R^4\) lattice points in each dilated subset, with absolute summands \(\gg R^{-2-4\operatorname{Re}s}\), so disjoint dyadic shells force divergence at and to the left of \(1/2\). In particular the log-squared derivative at zero needs analytic continuation or another regularization.

## The exact weighted test

Write \(\psi((z))=\omega_K(z)z\) for the CM Hecke character of \(E_d\) on Gaussian generators prime to \(2d\). The finite character \(\omega_K\) depends only on residues modulo \(4d\mathcal O_K\). Let \(w(r)=\overline{\omega_K(Q(r))}\). With
\[
\xi=\frac{\overline{\psi\circ N_{F/K}}}{\mathrm N_{F/\mathbb Q}},
\]
one has \(\xi((x))=w(x)/Q(x)\) for \(x\) coprime to the modulus. The primes ramified in this Hecke character are precisely those over \(2d\): the base character has that support, and \(F/K\) is unramified at those primes, so the local norms are onto the unit groups. The support of \(c\mathcal O_F\) therefore removes exactly the Euler factors already absent. The complex-conjugate Hecke character has the same \(L\)-function as \(\psi\circ N_{F/K}\) by complex conjugation of the ideals in \(F\). Artin factorization then gives \(L_F(\xi,s)=L(E_d,1+s)L(E_{3d},1+s)\).

By class number one, each integral ideal prime to \(c\) gives \(3456\) generator classes modulo \(V\), all with the same value of \(w(x)Q(x)^{-1}|Q(x)|^{-2s}\). The cosets indexed by \(r\) are \(V\)-stable and partition those generator classes. Multiplying (1) by \(w(r)\) and summing gives
\[
\frac1{3456\sqrt3}\sum_{r\in(\mathcal O_F/c\mathcal O_F)^\times}
  w(r)\Psi_s(A;r)
=L(E_d,1+s)L(E_{3d},1+s).
\tag{2}
\]
For continuation of an individual evaluation in (1), quotient first by the units congruent to one modulo \(c\). Such a unit has relative norm a Gaussian unit congruent to 1 modulo \(c\), hence relative norm 1. The generators in the fixed coset for each ideal form one orbit under these units. Replacing this unit group by \(V\) multiplies the sum by its finite index over \(V\). Since \(w(r)\) is a nonzero constant in the coset, the remaining sum is a scalar multiple of the partial \(L\)-function of \(\xi\) for the ray class represented by \(r\). These partial functions are finite combinations of the Hecke \(L\)-functions obtained by ray class characters, all with nontrivial angular type. In particular the second Taylor coefficient can be taken at zero. The first two weighted coefficients vanish, and the weighted second derivative in (2) is \(L(E_{3d},1)L''(E_d,1)\), with the companion factor known nonzero. Thus the missing equality for \(E_d\) is exactly the cancellation of the analytically continued log-squared cocycle on the single generator \(A\), paired with these finite weights.

## A Poisson regularization on the same unit interval

Extend \(w\) by zero on the nonunits modulo \(c\). For \(x\in\mathcal O_F\) write \(z_\pm=xe_\pm\), so \(Q(x)=z_+z_-\). Put \(P=2H\log\varepsilon\) and define
\[
\Theta(t,u)=\sum_{x\in\mathcal O_F}w(x)\overline{Q(x)}
 \exp\!\big(-\pi t(e^u|z_+|^2+e^{-u}|z_-|^2)\big),\qquad t>0 .
\]
The substitution \(x\mapsto x\varepsilon^H\) gives period \(P\) in \(u\), and the relative field involution makes \(\Theta(t,u)\) even in \(u\). Termwise unfolding the \(V\)-orbits in absolute convergence and using \(t_\pm=te^{\pm u}\), with Jacobian \(d^\times t_+\,d^\times t_-=2\,d^\times t\,du\), gives
\[
B(s):=\int_0^\infty t^{2+2s}\int_0^P\Theta(t,u)\,du\,\frac{dt}{t}
=\frac{3456}{2}\,\pi^{-2s-2}\Gamma(1+s)^2
 L(E_d,1+s)L(E_{3d},1+s).
\tag{3}
\]
The two single-variable gamma integrals produce \(\bar Q(x)|Q(x)|^{-2-2s}\). For each bounded \(u\)-interval the Gaussian sum decays exponentially at \(t=\infty\). Poisson summation gives exponential decay in \(1/t\) at zero, up to a fixed power of \(t\), since the zero-frequency Gaussian integral against \(\bar z_+\bar z_-\) vanishes. Thus the integral gives an entire continuation without termwise continuation of the raw rational cocycle.

The Poisson reflection is pointwise in \(u\). Let \(\mathfrak c=a_0\mathcal O_F\) be the conductor of \(w\), where \(a_0=(1+i)^3d\). The unramified local norm maps preserve each level of the unit filtration, as follows from the residue field norm and the trace map on successive principal-unit quotients. This gives the stated conductor from that of \(\omega_K\). The different is generated by \(\delta=\Phi_{12}'(\zeta)=4i-2\zeta\). Put \(\gamma=a_0\delta\) and \(C=24d^2\). The two complex absolute squares of \(\gamma\) both equal \(4C\), and \(Q(\gamma)=4i C\). Under the Euclidean Fourier convention \(\exp(-2\pi i\operatorname{Re}\sum z_j\bar b_j)\), the dual of \(a_0\mathcal O_F\) is \((2/\bar\gamma)\mathcal O_F\), and the lattice covolume is \(3|a_0|^4=C^2/3\).

For the dual frequency \(b=2v/\bar\gamma\), the finite character transform is the Gauss sum \(\tau=\sum_{x\bmod\mathfrak c} w(x)\exp(2\pi i\operatorname{Tr}_{F/\mathbb Q}(x/\gamma))\) times \(w(\bar v)^{-1}=w(v)\) on the units, and vanishes elsewhere. The Fourier transform of \(\bar z e^{-\pi T|z|^2}\) is \(-i\,T^{-2}\bar b e^{-\pi|b|^2/T}\). Its product at the two complex embeddings scales the quadratic polynomial by \(-t^{-4}\cdot 4/Q(\gamma)\). As \(|\tau|=C/3\), Poisson summation gives
\[
\Theta(t,u)=\epsilon\,C^{-2}t^{-4}\Theta(1/(Ct),-u),
\qquad \epsilon=i\tau/|\tau|.
\]
The Gauss factor can be evaluated directly. At every odd \(p\mid d\), the local weight is the quadratic character of the rational norm on \(\mathcal O_F/p\mathcal O_F\). The additive frequency induced by the CRT is a unit with square norm modulo \(p\), since the norms of \((1+i)^3\), \(d/p\) and \(\delta\) are \(64,(d/p)^4,144\), respectively. It therefore gives no quadratic sign. Because \(F/\mathbb Q\) is biquadratic and unramified at \(p\), the residue ring consists either of four copies of \(\mathbb F_p\) or of two copies of \(\mathbb F_{p^2}\). The products of the corresponding quadratic Gauss sums are both \(p^2\), by \(G(\eta)^2=\eta(-1)q\) over \(\mathbb F_q\). At 2, multiplication of a residue representative by the CRT factor \(d\) does not affect the CM unit character, since \(Q(d x)=d^2 Q(x)\) and \(d^2\equiv1\bmod4\). For \(x=a+b\zeta\) the complex trace calculation gives \(\operatorname{Tr}_{F/K}(x/\delta)=-ia/2\). Writing \(a=a_1+i a_2\), the phase at 2 is therefore \((-i)^{a_1+a_2}\). The eight representatives \(a_1+i a_2\), \(a_1\in\{0,1\},\ a_2\in\{0,1,2,3\}\), give the quotient \(\mathbb Z[i]/(1+i)^3\). Summing the 64 terms from \(a,b\) with weight the inverse primary unit of \(Q(a,b)\) gives \(-8i\). Combining the odd and dyadic factors gives \(\tau=-8i d^2\) and \(\epsilon=1\). [Lean checks of the finite sum and normalization constants](../CongruentToroidalJet.lean)

It follows that \(h(v)=e^{2v}\int_0^P\Theta(C^{-1/2}e^v,u)\,du\) is even and rapidly decaying in both directions. Equation (3) gives \(\int_{\mathbb R}h(v)\,dv=0\), and the missing second derivative vanishes exactly when
\[
\int_{\mathbb R} v^2 h(v)\,dv=0 .
\]
Thus the logarithmic cocycle has an explicit, convergent theta regularization. The pointwise reflection explains the first derivative, while the second even moment still needs its own cancellation. [Tate's Fourier analysis of Hecke zeta functions](https://renaissancenerd.github.io/assets/Tate_s_thesis.pdf)

For \(d=299\), the same calculation uses \(H=132\), index \(3168\), and the same field and rational cocycle formula. Its weighted second derivative is nonzero, by the certified complex enclosure and the nonzero companion central value. Membership of \(A\) in the corresponding congruence group, the rational cocycle identity and the elementary norm multiplication therefore do not themselves imply the needed cancellation. [Order-two control and companion](congruent-toroidal-jet-57715.md#the-generalized-hecke-chain)
