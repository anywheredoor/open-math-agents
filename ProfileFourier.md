# Recovering the terminal trace from the quadratic stress

For a pure-period backward self-similar profile, the velocity's terminal trace is fixed by a Gaussian-weighted Fourier moment of its quadratic stress. This yields a compatibility test for a candidate profile and its claimed leading tail. The derivation uses the bounds in [ProfileTail.md](ProfileTail.md) and applies to the full period in the Alpöge–Buckmaster construction. [Alpöge–Buckmaster, Section 1 and Appendix C](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

## The identity

Let \(W(s,y)\) be an exact smooth unit-viscosity profile of period \(S\) and let \(H_s(y)=e^{-s/2}U_*(e^{-s/2}y)\) denote the leading tail obtained from its terminal trace. For a function \(f(s)\), let \(f_n\) be its time Fourier coefficient with convention \(S^{-1}\int_0^S f(s)e^{-i\zeta s}\,ds\), where \(\zeta=2\pi n/S\). Write \(T=W\otimes W\), use the unitary spatial Fourier transform with phase \(e^{-iy\cdot\xi}\), and set \(P_\omega=I-\omega\otimes\omega\) for \(\omega\in\mathbb S^2\). For almost every \(r>0\) and \(\omega\),

\[
\widehat{(H_s)_n}(r\omega)=r^{-2+2i\zeta}\,h_n(\omega),\qquad
h_n(\omega)=-2i\int_0^\infty e^{-\rho^2}\rho^{2-2i\zeta}
                 P_\omega\bigl(\widehat T_n(\rho\omega)\,\omega\bigr)\,d\rho .
\tag{1}
\]

These integrals exist in \(L^2(\mathbb S^2)\). At least one \(h_n\) is nonzero for a nonzero profile. If the physical trace is continuously homogeneous of degree \(-1\), every \(h_n\) with \(n\ne0\) vanishes.

## Proof

On a Fourier annulus the transformed pressure can be projected away. For \(w(r,\omega)=\widehat W_n(r\omega)\) and \(b(r,\omega)=irP_\omega(\widehat T_n(r\omega)\omega)\), the profile equation becomes

\[
-\tfrac{r}{2}\partial_r w+(r^2-1+i\zeta)w+b=0.
\]

The drift term comes from \(\widehat{y\cdot\nabla W}=-3\widehat W-\xi\cdot\nabla_\xi\widehat W\). The projection commutes with \(\xi\cdot\nabla_\xi\) because it depends only on direction. Since \(\nabla W\in L^2\) and \(T\in L^2\), the equation holds on almost every radial line in the locally absolutely continuous sense. Its integrating factor gives

\[
\partial_r\left(e^{-r^2}r^{2-2i\zeta}w\right)
   =2e^{-r^2}r^{1-2i\zeta}b .
\]

By Cauchy–Schwarz in \(r\) the right-hand side is integrable from any radius to infinity for almost every direction. The expression in parentheses must tend to zero at infinity. A nonzero limit would force exponential growth incompatible with \(\int r^4|w|^2\,dr<\infty\). Integration back from infinity proves the formula for the limit \(h_n\) of the expression in parentheses at zero. In particular,

\[
\left\|e^{-r^2}r^{2-2i\zeta}w(r,\cdot)-h_n\right\|_{L^2(\mathbb S^2)}
\le 2\left(\int_0^r e^{-2\rho^2}\rho^2\,d\rho\right)^{1/2}
       \|\widehat T_n\|_{L^2(B_r)}.
\tag{2}
\]

The bound is \(O(r^{3/2})\), so after removing the integrating factor \(w-r^{-2+2i\zeta}h_n\) belongs to \(L^2\) near \(\xi=0\). On the other hand \(W-H_s\) belongs to \(L^2\) by the \(O(|y|^{-3})\) error at infinity and the local \(O(|y|^{-1})\) bound. As a function of \(s\), \(H_s\) is periodic since \(U_*\) has the discrete scaling. Its continuous covariance \(H_{s+\tau}(y)=e^{-\tau/2}H_s(e^{-\tau/2}y)\) implies

\[
\widehat{(H_s)_n}(e^{\tau/2}\xi)=e^{-\tau+i\zeta\tau}\widehat{(H_s)_n}(\xi).
\]

Each coefficient is represented by an \(L^2\) function on Fourier annuli, by \(W-H_s\in L^2\) and \(\nabla W\in L^2\). The covariance therefore makes it \(r^{-2+2i\zeta}\) times an \(L^2\) angular factor there. Two distinct factors cannot differ by an \(L^2\) function near zero, since their squared radial integral contains \(\int_0^1r^{-2}\,dr\). This identifies the angular factor with the limit in (2). A coefficient supported only at Fourier frequency zero would be a polynomial in physical space. The decay of \((H_s)_n\) excludes that polynomial. Thus vanishing of every \(h_n\) would imply \(U_*=0\), which excludes a nonzero profile by the endpoint argument in [ProfileTail.md](ProfileTail.md). Continuous degree \(-1\) homogeneity makes \(H_s\) constant in \(s\), giving the condition on the nonzero time modes.

## A Fourier shell must exceed the terminal-trace spectrum

In the setting above put \(V=r^2\widehat W\) and let \(A(r)=\|V(r)\|_{L^2_{s,\omega}}^2\), where the phase measure is normalized by the period. The tail level is \(A_0=\sum_n\|h_n\|_{L^2_\omega}^2\). The estimate (2) summed over the time coefficients gives \(A(r)-A_0=O(r^{3/2})\) as \(r\downarrow0\). With \(N=\mathbb P\operatorname{div}(W\otimes W)\), multiplying the Fourier radius equation by \(r^2\) and pairing with \(V\) gives

\[
 A'(r)=4r\left[A(r)+\operatorname{Re}\langle V(r),\widehat N(r)\rangle_{s,\omega}\right].
\tag{2a}
\]

The temporal derivative drops out by periodicity. This also follows by first summing finitely many temporal equations. On any compact radial interval bounded away from zero, the radial derivatives of the finite sums converge in \(L^1\) by Cauchy–Schwarz. The regularity and decay of the profile give \(\nabla W,\Delta W,N\in L^2_{s,x}\); thus \(A,rA,r\langle V,\widehat N\rangle\) are integrable for \(r\ge1\), and \(A(r)\to0\) at infinity.

The nonlinear energy pairing vanishes even for a profile with an infinite total kinetic energy. Indeed \(\int_0^\infty\operatorname{Re}\langle V,\widehat N\rangle\,dr=-\int\nabla W:(W\otimes W)=0\). The first equality is Plancherel on the two \(L^2\) factors \(\nabla W\) and \(W\otimes W\), using solenoidality to remove the Leray symbol. The second follows by cutting off \(W\cdot\nabla(|W|^2/2)\) and using \(|W|=O(|x|^{-1})\) to discard the cutoff term. Integrating (2a) with weight \(1/(4r)\), and subtracting \(A_0\) before integrating by parts, gives

\[
 4\|\nabla W\|_{L^2_{s,x}}^2=\int_0^\infty\frac{A(r)-A_0}{r^2}\,dr .
\tag{2b}
\]

Under the \(O(|y|^{-3})\) error assumption this is also the Fourier form of the physical renormalized kinetic energy. In fact \(W-H_s\) belongs to \(L^{4/3}_x\cap L^2_x\). Its transform belongs to \(L^4_\xi\cap L^2_\xi\), while \(\widehat H_s\) belongs to \(L^{4/3}(B_1)\) and \(L^2(B_1^c)\) by the uniform angular \(L^2\) bound on \(r^2\widehat H_s\). For example (1) bounds \(\sum_n\|h_n\|_{L^2_\omega}\) by the time Sobolev \(H^1\) norm of the stress in spatial \(L^2\). Split \(\widehat H_s\) into the two regions. Hausdorff–Young duality on the first and Plancherel on the second justify the cross pairing of \(W-H_s\) with \(H_s\). This identifies \(\int(|W|^2-|H_s|^2)\) with the radial integral in (2b), after averaging over a period. The physical energy formula gives positivity at every phase of a nonzero profile. Consequently the shell energy must exceed that of the corresponding trace on a set of radii of positive measure at each phase, even when the trace spectrum depends on phase and radius before averaging. [Renormalized energy formula](ProfileTail.md#energy-after-subtracting-the-terminal-tail)

In particular, every nonzero exact profile in this class needs a band of positive radii on which \(A(r)>A_0\). This excludes constructing such a profile by any linear Fourier filter of its own terminal trace that contracts each frequency fiber. For example, a spatial convolution of \(H_s\) with a probability measure, even depending on the phase \(s\), gives \(A(r)\le A_0\) at every radius. The conclusion also holds if the filter contracts only the combined phase and angular fiber at each radius. The equation can still select profiles whose intermediate frequencies are amplified.

Integrating (2a) with weight \(1/4\) instead gives another necessary identity, with \(\Lambda=(-\Delta)^{1/2}\),

\[
 \frac{A_0}{4}+\|\Lambda^{3/2}W\|_{L^2_{s,x}}^2
   =-\operatorname{Re}\langle\Lambda W,N\rangle_{s,x}.
\tag{2c}
\]

The positive trace term remains at the scaling-critical exponent, even though \(\|\Lambda^{1/2}W\|_2\) is infinite for a nonzero trace. For a trial with projected residual \(F=\mathbb P\operatorname{div}G\), where \(G\in L^2_{s,x}\) and \(F\in L^2_{s,x}\), the same derivation replaces \(N\) in (2a) and (2c) by \(N-F\). The stress estimate gives the same low-radius rate in (2a). The left side of (2b) changes to \(4(\|\nabla W\|_2^2+\langle\nabla W,G\rangle)\). Taking the infimum over stress representations gives

\[
 \|F\|_{L^2_s\dot H^{-1}_x}\ge
 \frac{|\,D-E/4\,|}{\sqrt D},\qquad D=\|\nabla W\|_2^2,
 \quad E=\int_0^\infty (A(r)-A_0)r^{-2}\,dr .
\]

The infimum is realized by \(G_{ij}=-\partial_j(-\Delta)^{-1}F_i\) for a solenoidal \(F\). A trial with contractive spectrum has \(E\le0\), so its projected residual in this dual velocity norm is at least \(\|\nabla W\|_2\). The estimate gives a separate diagnostic for approximations that match high-radius traces or minimize a differential residual.

The radius bound (2) gives a quantitative amount of spectral amplification. Put \(T_2=\|W\otimes W\|_2\), \(D=\|\nabla W\|_2^2\), and

\[
 C=(e^2-1)A_0+e^2\left(\frac4{\sqrt3}\sqrt{A_0}\,T_2+\frac43 T_2^2\right).
\]

For \(0<r\le1\), (2) gives \(A(r)-A_0\le Cr^{3/2}\). Here \(e^{2r^2}-1\le(e^2-1)r^2\) and the near-zero integral in (2) is at most \(r^3/3\). Let \(\delta=\sup_r[A(r)-A_0]_+\). If \(\delta\le C\), bound the positive part of the integral in (2b) using \(Cr^{3/2}\) up to \(r=(\delta/C)^{2/3}\) and \(\delta\) beyond. The result is \(4D\le3 C^{2/3}\delta^{1/3}\). Together with the case \(\delta>C\), every nonzero profile satisfies

\[
 \delta\ge \min\left\{C,\frac{(4D/3)^3}{C^2}\right\}.
\]

Thus checking agreement with the leading Fourier trace on its own does not control the necessary intermediate spectrum.

### The two helical polarizations have equal weighted budgets

On the solenoidal fiber at direction \(\omega\), the Hermitian involution \(K_\omega=i\omega\times\) has eigenvalues \(1,-1\). Put \(A_\pm(r)=\|\frac12(I\pm K_\omega)V(r)\|_{L^2_{s,\omega}}^2\) and let \(A_{0,\pm}\) be the corresponding tail levels. Pair the same Fourier radius equation with \(K_\omega V\). It gives (2a) with \(A\) replaced by \(A_+-A_-\) and \(V\) in the nonlinear pairing replaced by \(K_\omega V\). The nonlinear helicity pairing vanishes, since

\[
 \int_0^\infty r\operatorname{Re}\langle K_\omega V,\widehat N\rangle\,dr
 =\langle\operatorname{curl}W,N\rangle=0.
\]

Indeed the solenoidal projection annihilates the gradient in the Lamb-vector formula for convection and the curl pairs pointwise to zero with its cross product with \(W\). Integrating the shell identity gives

\[
 \frac{A_{0,+}}4+\int_0^\infty r A_+(r)\,dr
 =\frac{A_{0,-}}4+\int_0^\infty r A_-(r)\,dr .
\]

A nonzero exact periodic profile thus requires both helical polarizations. If its terminal spectrum has a strictly larger positive than negative helical level, then its spectrum must favor the negative polarization at some positive radius. For a trial the difference between the two weighted budgets equals \(\langle\operatorname{curl}W,F\rangle\), giving a projected \(L^2\) residual bound after division by \(\|\operatorname{curl}W\|_2\). This is the Fourier form of the physical truncated helicity test. The analogous finite-energy dynamical identity is the spin balance of Lerner and Vigneron. [Physical helicity balance](ProfileTail.md#the-helicity-balance-for-a-reciprocal-distance-tail) · [Lerner and Vigneron, Theorem 3.1](https://doc.global-sci.org/uploads/Issue/CMR/v38n4/384_449.pdf#page=23)

### A velocity envelope bound from both helical signs

For either helical polarization, the fractional Hardy inequality improves after separating the angular degrees of the vector field. If \(f=\tfrac12(I\pm K)f\) in Fourier space, then

\[
 \int \frac{|f(y)|^2}{|y|}\,dy
 \le C_{mathrm h}\|\Lambda^{1/2} f\|_2^2,
 \qquad C_{mathrm h}=\frac1\pi+\frac{3\pi}{16}.
\]

To verify the constant, use the orthonormal helical vector harmonics \((\nabla_SY_l^m\pm i\,\omega\times\nabla_SY_l^m)/\sqrt{2l(l+1)}\), \(l\ge1\). The toroidal summand has scalar Cartesian degree \(l\). Each Cartesian component of the gradient summand splits into degrees \(l-1,l+1\). More explicitly, set \(H_l=r^lY_l^m\). On the unit sphere the lower-degree projection of \(\omega_iY_l^m\) is \(\partial_iH_l/(2l+1)\), by subtracting \(r^2\partial_iH_l/(2l+1)\) from the degree-\(l+1\) polynomial \(y_iH_l\). Using \(\nabla_S Y=\nabla H_l-l\omega Y\) and \(\|\nabla H_l\|_{L^2(S^2)}^2=l(2l+1)\|Y\|_2^2\), the fractions of total helical mass in scalar degrees \(l-1,l,l+1\) are \((l+1)/(2(2l+1)),1/2,l/(2(2l+1))\). Projection to each scalar degree commutes with simultaneous rotation of the argument and vector. Thus different total-degree irreducible spaces remain orthogonal after projection, with the same fractions for each azimuthal harmonic. The Fourier transform preserves each Cartesian scalar degree.

In scalar degree \(j\) the Hardy constant on the right is \(c_j=\Gamma((j+1)/2)^2/[2\Gamma((j+2)/2)^2]\). These constants decrease with \(j\) by logarithmic convexity of the gamma function. For a helical degree \(l\), the right-side coefficient is bounded by the weighted average of \(c_{l-1},c_l,c_{l+1}\) with the given fractions. For \(l=1\) this is \(c_0/3+c_1/2+c_2/6=1/\pi+3\pi/16\). All \(l\ge2\) have coefficient at most \(c_1=2/\pi\). Summing the scalar Hardy inequalities proves the bound. [Bogdan and Merz, equations (1.13)–(1.14)](https://arxiv.org/html/2506.08115v1#S1)

Let \(M=\sup_{s,y}|y|\,|W(s,y)|\), \(D_\pm=\|\Lambda^{3/2}W_\pm\|_2^2\), and write \(L\) for the common helical budget \(D_\pm+A_{0,\pm}/4\). With \(W_\pm\) the two helical projections, the Lamb-vector pairing in (2c) is

\[
 \langle\Lambda W,N\rangle_{s,x}
 = 2\int \det(\Lambda W_+,W,\Lambda W_-)\,dy\,ds .
\]

This follows by writing \(\operatorname{curl}W=\Lambda W_+-\Lambda W_-\), expanding the determinant, and using antisymmetry. The Hardy bound and Cauchy–Schwarz give \(|\langle\Lambda W,N\rangle|\le2C_{\mathrm h}M\sqrt{D_+D_-}\). Since the left side of (2c) is \(2L\), a nonzero periodic profile must satisfy

\[
 C_{\mathrm h} M\ge\frac{L}{\sqrt{(L-A_{0,+}/4)(L-A_{0,-}/4)}}\ge1 .
\]

Both denominators are positive for a nonzero profile. If one viscous term vanished, its helical component and hence its trace would vanish, making the common budget zero. The trace terms quantify the additional envelope needed when a substantial part of either budget is already in the terminal trace. [Determinant formulation for finite-energy flows](https://arxiv.org/abs/2203.07950)

For a smooth finite-energy unforced evolution, the same determinant estimate in the ordinary \(\dot H^{1/2}\) energy identity gives a continuation condition without periodicity. If at every sufficiently late time there is a center \(z(t)\) with \(\sup_x |x-z(t)|\,|u(x,t)|\le \nu/C_{\mathrm h}\), apply the Hardy inequality centered at that point. Translation preserves the helical projections. Then the \(\dot H^{1/2}\) norm is nonincreasing on that interval, since \(2\sqrt{D_+D_-}\le D_++D_-\). Its Sobolev bound on \(L^3\) gives continuation by the endpoint criterion. This provides an explicit smallness threshold for the velocity envelope and leaves unrestricted envelopes open. [Escauriaza, Seregin and Šverák, endpoint regularity](https://www.mathnet.ru/links/9be8004cf2be198cd1f6f6011fa93ed7/rm609_eng.pdf)

An angular average can replace the maximum over directions. For each late time and chosen center put \(b(\omega)=\sup_{r>0}r|u(z+r\omega,t)|\) and use the uniform probability measure \(d\mu=d\omega/(4\pi)\) on the sphere. For any scalar or vector field \(f\),

\[
 \int_{\mathbb R^3}|u(y,t)|\,|f(y)|^2,dy
 \le 2\|b\|_{L^2(S^2,d\mu)}\|\Lambda^{1/2}f\|_2^2 .
\]

For fixed radius, Hölder and Beckner's sphere inequality give \(\int b|f|^2\,d\mu\le\|b\|_2\sum_j(2j+1)\|f_j\|_{L^2(d\mu)}^2\) in scalar spherical degrees about \(z\). Indeed the normalized critical \(H^{1/2}(S^2)\)-to-\(L^4\) form has eigenvalues \(2j+1\). Apply the scalar version componentwise for vector fields. Integrate with \(r\,dr\) and use the Hardy constant \(\kappa_j=1/c_j\) of each scalar degree. The inequality \(\kappa_j\ge j+1/2\) follows by taking the operator-monotone square root of the radial Hardy form bound \(-\Delta\ge (j(j+1)+1/4)r^{-2}\) on degree \(j\). Thus \((2j+1)/\kappa_j\le2\), proving the displayed form bound. [Beckner's sphere Sobolev inequality](https://annals.math.princeton.edu/1993/138-1/p05) · [Angular Hardy comparison](https://arxiv.org/pdf/math-ph/0702056#page=7)

Apply the last form bound to \(\Lambda u_+\) and \(\Lambda u_-\) and use Cauchy–Schwarz in the determinant. The same continuation argument applies if at each sufficiently late time a center can be chosen with \(\min\{C_{\mathrm h}\|b\|_\infty,2\|b\|_{2}\}\le\nu\). In particular the angular condition allows high pointwise values on a small set of directions when the root-mean-square envelope remains at most \(\nu/2\).

### The shell balances along a variable dilation

For the generalized continuation equation with linear part \(\partial_s-\Delta+(1-g)+g y\cdot\nabla\), take \(2/5<g<4/7\), \(\beta=(1-g)/g\) and \(p=3-\beta\). Consider a smooth periodic solution with leading tail satisfying the free transport equation and with sufficiently many differentiated decay bounds \(O(r^{-\beta-j})\). Let \(V=r^p\widehat W\), \(A=\|V\|^2_{s,\omega}\), and \(B=\langle V,K_\omega V\rangle_{s,\omega}\). The same proof as (1) gives a phase-gauged limit at zero. Its error in angular and phase \(L^2\) is \(O(r^{p-1/2})\), by Cauchy–Schwarz on the stress in \(L^2\). Denote the resulting limits of \(A,B\) by \(A_0,B_0\). The Fourier radius equation is now \(-g r V_r+\partial_s V+r^2 V+r^p\widehat N=0\). Multiplying its shell equation by \(r^{3-2p}\) gives

\[
D=\left(\frac52g-1\right)\int_0^\infty (A-A_0)r^{2-2p}\,dr .
\]

The nonlinear energy pairing cancels with this weight. The endpoint at zero vanishes after subtracting \(A_0\), since the stated error exponent exceeds \(2p-3\). In particular spectral amplification remains necessary on both sides of \(g=1/2\).

For helicity use the multiplier \(r^{4-2p}\) and set \(d=4-2p=2\beta-2\). The nonlinear helicity pairing again vanishes. The identity becomes

\[
\int_0^\infty r^{d+1}B(r)\,dr
=\begin{cases}
-\dfrac{gd}{2}\displaystyle\int_0^\infty r^{d-1}B(r)\,dr,&d>0,\\[4pt]
-B_0/4,&d=0,\\[4pt]
-\dfrac{gd}{2}\displaystyle\int_0^\infty r^{d-1}(B(r)-B_0)\,dr,&d<0.
\end{cases}
\]

Here the first case uses an integrable physical helicity, and the third subtracts the divergent leading helicity. For a family with uniform decay of the large-radius Fourier spectrum and uniform error in its small-radius limit, the critical term is recovered from either side. For \(d>0\), the near-zero part of the integral has leading term \(B_0/d\), and for \(d<0\) the large-radius integral has the same term from subtracting \(B_0\). The remaining integrals multiplied by \(d\) tend to zero. A continuation using a single helical sign would therefore need to acquire the other sign or lose its nonzero limit by the critical dilation. [Continuation parameter](RadialProfileCertificate.md#sampling-the-full-free-inverse-in-log-radius)

## A certified error bound for a candidate

Let \(\overline W\) be an approximate profile with the same period and bounds \(|W|\le C/r\), \(|\overline W|\le\overline C/r\). Assume \(W-\overline W\) belongs to \(L^2([0,S];\dot H^1(\mathbb R^3))\) with its \(L^6\) spatial representative, and let \(\delta^2=S^{-1}\int_0^S\|\nabla(W-\overline W)\|_2^2\,ds\). Compute the right-hand side of (1) using \(\overline T=\overline W\otimes\overline W\) to obtain \(\overline h_n\). Derivatives and tensors in this estimate use the Frobenius norm. Hardy's inequality gives

\[
\|T(s)-\overline T(s)\|_2
\le (C+\overline C)\|(W(s)-\overline W(s))/|y|\|_2
\le 2(C+\overline C)\|\nabla(W(s)-\overline W(s))\|_2.
\]

By Cauchy–Schwarz, the operator from a single stress coefficient to (1) has \(L^2(\mathbb R^3)\)-to-\(L^2(\mathbb S^2)\) norm at most
\(2(\int_0^\infty e^{-2\rho^2}\rho^2\,d\rho)^{1/2}=\pi^{1/4}/2^{3/4}\). Summing the squared errors in the time modes and using Plancherel in space and time gives

\[
\left(\sum_{n\in\mathbb Z}\|h_n-\overline h_n\|_2^2\right)^{1/2}
\le 2^{1/4}\pi^{1/4}(C+\overline C)\delta.
\tag{3}
\]

One can compare certified angular coefficients derived from the tail with those obtained from the nonlinear stress, propagating errors in the period and Fourier integrals as well as (3). A discrepancy larger than the combined bounds excludes the proposed tail and candidate together. Agreement supplies a necessary condition for the candidate. The published figures do not provide the stress or tail coefficients needed to run this test.

## A nonzero limit from a uniformly controlled sequence of fits

The trace moment also applies when the pressure-projected momentum residual is a nonzero field \(F\in Y=L^2_t L^2_y\). In this section the phase integrals use probability measure over the period. With the convention \(F=(\partial_t-L_0)U+\mathbb P\operatorname{div}(U\otimes U)\), the angular Fourier trace changes to

\[
h_n(\omega)=2\int_0^\infty e^{-r^2}r^{1-2i\zeta}P_\omega\widehat F_n(r\omega)\,dr
 -2i\int_0^\infty e^{-r^2}r^{2-2i\zeta}P_\omega(\widehat T_n(r\omega)\,\omega)\,dr .
\tag{4}
\]

The radial integrating-factor calculation gives a limit in angular \(L^2\) at zero. When \(U-H\in L^2\), this limit is the Fourier coefficient of the leading trace \(H\). Indeed, a different angular limit would give a nonzero \(r^{-2+2i\zeta}\) difference to \(\widehat H_n\) in angular \(L^2\), contradicting its spatial \(L^2\) integrability near zero. Cauchy–Schwarz with the radial measure \(r^2dr\) and phase Parseval give

\[
\left(\sum_n\|h_n\|_2^2\right)^{1/2}
\le (2\pi)^{1/4}\|F\|_Y+\frac{\pi^{1/4}}{2^{3/4}}\|T\|_Y .
\tag{5}
\]

The first term also bounds the error from omitting \(F\) in (4), uniformly in the period.

For a physical tail coefficient of the form \(\rho^{-a}Y_l(x/\rho)\), with \(a=1+2i\zeta\) and Cartesian spherical harmonic \(Y_l\) of degree \(l\), its unitary Fourier angular multiplier is

\[
d_l(\zeta)=(-i)^l2^{3/2-a}\frac{\Gamma((l+3-a)/2)}{\Gamma((l+a)/2)}.
\tag{6}
\]

Write \(Y_l=H_l/\rho^l\) with \(H_l\) harmonic homogeneous. Insert the Gaussian integral for \(\rho^{-a-l}\), then apply \(H_l(i\nabla_\xi)\) to its transformed Gaussian. The result has radial power \(r^{a-3}\) and the factor (6). Both gamma arguments have positive real part, so these factors are continuous and nonzero for finite real \(\zeta\). A uniform nonzero modulus of the physical tail pairing with a fixed finite angular test in one time mode therefore gives a bounded family of tests of \(h_n\). Divide each spherical coefficient of the angular test by the conjugate of its multiplier in (6). This gives a test \(g_\zeta\) that varies continuously in the angular norm. The fundamental pairing used by the rational fits has such a finite spherical expansion in Cartesian components. A change from the dimensionless to the physical scale multiplies the tail coefficient by a fixed positive amplitude and a unit phase, which preserve a nonzero modulus lower bound.

Suppose a sequence of smooth solenoidal fits \(U_j\) has periods in a compact subinterval of \((0,\infty)\), and write the equations on a common phase circle. Assume the following bounds.

- The pressure-projected momentum residual tends to zero weakly in \(Y\). It suffices to bound these residuals in \(Y\) and drive their free-inverse norms in \(X=L^2_t\dot H^1\) to zero.
- The gradient norms are bounded uniformly in phase and the Laplacian norms are bounded in \(Y\).
- Each fit differs from its reciprocal-distance, phase-matched leading tail by a field in \(Y\), and the modulus of a fixed finite angular pairing in one time mode stays bounded away from zero.

For the free-inverse condition, write \(z_j=R_{\omega_j}F_j\), where \(\omega_j\) is the phase frequency, and \(F_j=(\omega_j\partial_\theta-L_0)z_j\) since \(F_j\) is solenoidal. If \(z_j\to0\) in \(X\), Sobolev gives convergence to zero in \(L^2_tL^2\) on bounded spatial balls. Testing the free equation against a smooth compactly supported function shows \(F_j\to0\) in distributions by moving the derivatives onto the test and using bounded frequencies. The uniform \(Y\) bound upgrades this to weak convergence in \(Y\).

These conditions imply a nonzero unforced periodic limit. On each bounded ball the fields are bounded in \(L^2_tH^2\) by their gradient and Laplacian bounds and the spatial \(L^6\) estimate. The phase derivative is bounded in \(L^2_tL^2\) there by the equation, the bounded spatial dilation coefficient on the ball, and the product bound from the mixed gradient and Laplacian norms. In particular \(N_j=(U_j\cdot\nabla)U_j\) is bounded globally in \(Y\), as is its Leray projection. Rellich compactness for the finitely many low temporal Fourier coefficients and interpolation for the discarded temporal coefficients give a subsequence converging strongly in \(L^2_tH^1\) on every strictly smaller ball. More precisely the discarded time coefficients have \(L^2_tL^2\) norm bounded by a constant times the reciprocal of their minimum frequency, while their \(L^2_tH^2\) norms remain bounded. The stresses converge locally in \(L^1\). Thus the weak global \(Y\) limit of \(N_j\) is identified in distributions with \((U\cdot\nabla)U\).

Take a further subsequence for which the periods converge. The projected equation passes to the limit in distributions. The limit retains the gradient and Laplacian bounds by weak lower semicontinuity. Its convection is in \(Y\), so uniqueness of the free periodic solution identifies it with the free inverse of its projected negative convection. In particular it is continuous in the gradient norm and satisfies the periodic mild equation.

To exclude a zero limit, apply the first integral in (4) to the full free source \(F_j-\mathbb P N_j\). On the fixed time mode, its pairing with \(g_{\zeta_j}\) is the spatial Fourier \(L^2\) pairing of that source coefficient with

\[
2e^{-r^2}r^{-1+2i\zeta_j}P_\omega g_{\zeta_j}(\omega).
\]

These test fields are strongly continuous in spatial \(L^2\) as the frequencies converge. The radial weight has square integral \(\int_0^\infty 4e^{-2r^2}dr\) in the Fourier volume measure. If \(U=0\), then both \(N_j\) and \(F_j\) converge weakly to zero in \(Y\). The trace pairing tends to zero, which contradicts its assumed lower bound. The resulting nonzero periodic mild solution would give whole-space breakdown by the existing implication. The current sequence of fits has positive residual bounds, and these hypotheses have yet to be established along an infinite sequence. [Free inverse and breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

## Compactness with a velocity normalization

A fixed velocity test gives a second criterion. Assume the periods belong to a compact subinterval of \((0,\infty)\) and the trial gradients are bounded uniformly in \(L^4_sL^2_x\). For each trial assume its projected residual is in \(Y\), with

\[
z_j=R_{\omega_j}F_j\longrightarrow0\quad\text{in }X.
\]

Replace the tail normalization by \(|\ell(U_j)|\ge c>0\) for any fixed bounded linear functional \(\ell\) on \(X\) on the common phase circle. One example is the gradient pairing with a fixed smooth compactly supported phase-periodic field. A test in a nonzero temporal harmonic can also impose genuine time dependence.

Let \(N_j=(U_j\cdot\nabla)U_j\). Sobolev and Hölder give a uniform bound in \(L^2_sL^{3/2}_x\). The fields \(W_j=U_j-z_j\) solve the free equation driven by \(-\mathbb P N_j\). They coincide with the mild integral in (1) of the mild certificate, applied to \(-N_j\), since the difference with that integral solves the homogeneous free equation in \(X\). The logarithmic Fourier radius integrating factor gives uniqueness in \(X\) separately at each temporal frequency.

The mild integral is bounded from \(L^2_sL^{3/2}_x\) to \(X\) by Minkowski with the integrable kernel envelope \(g(v)=e^{v/2}(e^v-1)^{-3/4}\). The same estimate justifies the free distributional equation by approximation with smooth sources. [Mild integral and kernel envelope](MildProfileCertificate.md#bounded-bilinear-operator)

The resulting \(W_j\) are precompact in \(L^2_sH^1_x(B)\) on every fixed ball \(B\). To prove this, first discard \(v\) near zero and infinity. The envelope and Sobolev control the error in \(L^2_sH^1_x(B)\). On the retained interval the spatial kernel is \(e^v\mathcal O_{e^v-1}(x-e^{v/2}y)\), where \(\mathcal O_t\) is the projected heat kernel. The kernel and its first spatial derivatives lie in \(L^3_x\) and depend continuously on \(t\) there, by Hausdorff–Young applied to the Gaussian Leray multiplier and its first derivative factors. For bounded \(x\), Hölder with the \(L^3\) tails of these kernels allows a uniform cutoff of the source in \(y\). On the remaining compact sets approximate the kernel and its spatial derivatives uniformly by freezing \(v\) on intervals and \(y\) on cells. The resulting finite-rank spatial coefficients are time integrals of cell averages of \(N_j(\theta-v/S_j)\). Each is uniformly Hölder of exponent \(1/2\) in \(\theta\), by translating the integration interval and applying Cauchy–Schwarz to the change. These approximations are precompact by Arzelà–Ascoli and have arbitrarily small error in \(L^2_sH^1_x(B)\).

Since \(z_j\to0\) in \(X\), Sobolev gives the same local strong convergence for \(U_j\) along a subsequence. The limit \(U\) inherits the \(L^4_s\dot H^1_x\) bound. The convection converges in local distributions and hence weakly in \(L^2_sL^{3/2}_x\) after passing to a subsequence. Take the periods to converge and pass to the free equation for \(W_j\) in distributions. Boundedness of Leray on \(L^{3/2}_x\) justifies passing to the projected source. This identifies \(U\) with the periodic mild integral driven by its own negative convection. Also \(U_j\rightharpoonup U\) in \(X\) by the global bound and local identification, so \(|\ell(U)|\ge c\). Alternatively, a uniform positive lower bound on \(\|\nabla U_j\|_{L^2_{s,x}(B)}\) for a fixed ball \(B\) suffices by the local strong convergence.

In physical time on any compact subinterval of \((-infty,0)\), the resulting ancient flow lies in \(L^4_tL^6_x\). Splitting its mild integral at an earlier time \(a\) where the integral and \(\dot H^1\) slice are defined gives the ordinary Duhamel identity on \([a,b]\). The local \(\dot H^1\) mild solution from that slice agrees with the limiting flow for their common lifespan. Indeed the Duhamel bilinear term in divergence form has \(L^4_tL^6_x\) norm bounded by a constant times the product of the two \(L^4_tL^6_x\) norms. Heat smoothing from \(L^3_x\) to \(L^6_x\) with one derivative gives the time kernel \((t-\tau)^{-3/4}\), and the one-dimensional fractional integration bound maps \(L^2_t\) to \(L^4_t\). Subdivide the interval so both flows have small \(L^4_tL^6_x\) norm on each piece. The bilinear estimate applied to their difference gives uniqueness. The gradient energy estimate

\[
\frac{d}{dt}\|\nabla u\|_2^2+\|\Delta u\|_2^2
\le C\|u\|_6^4\|\nabla u\|_2^2
\]

follows from spatial interpolation of \(\nabla u\) into \(L^3\) and Young's inequality. It keeps the strong solution in its \(\dot H^1\) continuation class through \(b\). Since the negative time interval is arbitrary, the limit has the continuous gradient and smoothness required by the breakdown implication. [Breakdown implication for a nonzero mild profile](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

The criterion permits unbounded Laplacian norms and unbounded raw momentum residuals. Its unverified hypothesis for the calculated fits is the existence of a normalized sequence with bounded \(L^4_s\dot H^1_x\) norms and vanishing free-inverse residual. [Distant helicity repairs](ProfileTail.md#changing-the-tail-at-small-gradient-cost)

The rotation gap gives a complementary obstruction to this sequence. Fix a Type I constant \(C\), a compact period interval, an upper bound on the \(L^4_s\dot H^1_x\) norm, and a fixed ball with a positive lower bound on the local gradient norm in \(L^2_{s,x}\). For all sufficiently high cyclic rotation orders, the free-inverse residual is then bounded away from zero uniformly among smooth trials satisfying these bounds. Otherwise the compactness argument would yield a nonzero exact limit. The Type I bound passes to the smooth limit by local convergence. For bounded orders, a subsequence has fixed cyclic symmetry, which persists in the limit. If the orders diverge, the limit is axisymmetric, since multiples of the symmetry angles converge to any prescribed rotation and rotation acts continuously on local \(L^2\). Both possibilities contradict the uniform rotation cutoff. The argument gives existence of the lower bound, with its numerical size left open. [Rotation gap](ProfileTail.md#a-uniform-gap-from-axisymmetry)

## A compactness test using velocities and stresses

A uniform pointwise Type I envelope permits a test that uses only a weighted velocity norm. Use the unit phase circle, periods \(S_j\) in a compact subinterval of \((0,\infty)\), and the weight \(\rho(y)=(1+|y|^2)^{-1}\). Let \(U_j\) be fields satisfying \(|U_j(\theta,y)|\le C/(1+|y|)\). Define the periodic stress response by

\[
\mathcal D_S T(\theta)
=\int_0^\infty e^{3v/2} e^{(e^v-1)\Delta}
     \mathbb P\operatorname{div}d_{e^{-v/2}} T(\theta-v/S)\,dv,
\qquad d_\mu T(y)=\mu^3T(\mu y).
\]

Suppose

\[
\inf_j\|\rho U_j\|_{L^2_{\theta,y}}>0,\qquad
\|\rho (U_j+\mathcal D_{S_j}(U_j\otimes U_j))\|_{L^2_{\theta,y}}\longrightarrow0 .
\]

Then a subsequence converges locally in velocity to a nonzero exact periodic profile. The conditions concern only velocities and quadratic stresses. For a smooth trial with gradient in \(X\) and projected momentum residual in \(Y\), its defect \(U_j+\mathcal D_{S_j}(U_j\otimes U_j)\) agrees with its free-inverse residual by uniqueness. [Mild integral](MildProfileCertificate.md#bounded-bilinear-operator)

The stresses are uniformly bounded in \(Y=L^2_\theta L^2_y\). From heat smoothing with one derivative from \(L^2_y\) to \(L^4_y\) and the \(L^2_y\) scaling of \(d_{e^{-v/2}}\), the operator has bound from \(Y\) to \(L^2_\theta L^4_y\) with integrable envelope

\[
C_0 e^{3v/4}(e^v-1)^{-7/8}.
\]

The factor \(e^{v/2}\) beyond the prefactor in the velocity mild integral comes from moving the divergence through the dilation. The envelope also proves strong continuity in \(S>0\) at a fixed stress, since phase translations are strongly continuous on \(Y\).

The stress responses are precompact in \(L^2_\theta L^4(B_R)\) on each fixed ball. First truncate \(v\) to a compact interval inside \((0,\infty)\). The envelope controls both discarded ends. In the retained kernel, the derivative of the projected heat kernel has uniformly small spatial \(L^2\) tails as the source variable tends to infinity, by Plancherel and continuity in the heat parameter. For \(y\) in the fixed output ball, Cauchy–Schwarz therefore permits a uniform source cutoff. Sample the remaining continuous kernel on finite source cells and \(v\) intervals. The resulting spatial coefficients are finitely many integrals of stress cell averages over translated phase intervals. They are bounded and equicontinuous by Cauchy–Schwarz, with uniform Hölder exponent \(1/2\). Arzelà–Ascoli proves compactness for each finite approximation, and the uniform errors tend to zero.

The vanishing weighted defect now gives local \(L^2_{\theta,y}\) convergence of a subsequence of \(U_j\). The Type I envelope makes the stresses converge strongly in all of \(Y\), by pointwise subsequence convergence and the integrable dominating square \(C^4(1+|y|)^{-4}\). It also gives strong convergence of \(\rho U_j\) in \(L^2_{\theta,y}\). Thus the limit \(U\) is nonzero and, by the operator bound and period continuity, satisfies \(U=-\mathcal D_S(U\otimes U)\) at a subsequential limiting period. The projection in \(\mathcal D_S\) supplies the solenoidal constraint on \(U\).

With physical reconstruction \(u(t,y)=(-t)^{-1/2}U(-\log(-t)/S,y/\sqrt{-t})\), one has \(\|u(t)\|_4\le C_1(-t)^{-1/8}\). For fixed \(t<0\) the mild integral from \(-\infty\) converges in \(L^4\): the smoothing bound at \(\tau<t\) is \(C_2(t-\tau)^{-7/8}\|u(\tau)\|_4^2\), integrable at both ends. Splitting at a finite \(a<t\) where the identity holds gives the usual Duhamel formula. On each compact negative-time interval the time kernel is locally integrable and the \(L^4\) bound is uniform. This gives a continuous \(L^4\) representative, uniqueness by contraction on short intervals, and smoothness by local mild regularity. The period and the Type I envelope pass to the smooth representative, which has exactly the decay sought for the whole-space breakdown implication. [Local mild regularity and breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

### A gradient bound for the stress response

The stress response also maps \(Y\) to \(X=L^2_\theta\dot H^1_y\), with norm at most \(2\). In the logarithmic Fourier radius \(q\), the source as a stress has transformed factor \(h=e^q H\), where \(\|H\|_2\le\|T\|_2\) per harmonic. In (1) of the radial inverse, the magnitude of the scalar kernel is then

\[
K(q,u)=2e^{(q-u)/2}e^{2u}e^{e^{2q}-e^{2u}}\mathbf 1_{\{u\ge q\}} .
\]

The row integral is at most \(1\) by dropping \(e^{(q-u)/2}\). The column integral, with \(x=e^{2u}\), is \(x\int_0^1 \tau^{-3/4}e^{-x(1-\tau)}\,d\tau\). On \((0,1/3)\) bound it by \(6/(e\,3^{1/4})\), using the maximum of \(xe^{-2x/3}\). On \((1/3,1)\) the bound is \(3^{3/4}\). Their sum is less than \(4\). Schur's test and Parseval give the uniform estimate. The operator on \(X\) is strongly continuous in the period for a fixed stress: on a fixed harmonic the oscillatory kernel factors are unit-modulus multipliers in \(q,u\), and the bound is uniform for omitted harmonics. [Free inverse in logarithmic radius](RadialProfileCertificate.md#a-scalar-inverse-in-logarithmic-fourier-radius)

In particular a Type I bounded trial sequence whose defects vanish in \(X\) is precompact in the global gradient norm. Such defects vanish in the weighted velocity norm by Sobolev and \(\rho\in L^3_y\). The local velocity compactness proof gives strong stress convergence in \(Y\), and the gradient estimate and period continuity then give global strong convergence in \(X\). A positive lower bound on the global gradient norm can serve as the nonzero normalization in this version. An infinite sequence with vanishing defect has yet to be verified.

The stronger velocity weight \(\rho_1(y)=(1+|y|^2)^{-1/2}\) also gives a stability test. If \(U,V\) have Type I envelope constants \(C_U,C_V\), then

\[
\|U\otimes U-V\otimes V\|_Y\le(C_U+C_V)\|\rho_1(U-V)\|_Y .
\]

By Hardy, \(\|\rho_1\mathcal D_S T\|_Y\le2\|\mathcal D_ST\|_X\le4\|T\|_Y\). Consequently, if \(U\) is exact at the period \(S\),

\[
\|\rho_1(V+\mathcal D_S(V\otimes V))\|_Y
\le [1+4(C_U+C_V)]\|\rho_1(U-V)\|_Y.
\]

An exact lower bound for the defect in the weaker weight \(\rho\) is therefore also an obstruction to a small correction in the \(\rho_1\) norm. Both bounds use velocity envelopes and remain valid without a bound on second derivatives.

### Controlling the pointwise envelope of a stress response

For a tensor with \(M=\|(1+|y|)^2T\|_{L^\infty_{\theta,y}}\) finite, let \(\delta=\|T\|_Y\). Over a compact period interval there is a constant \(C_3\) such that

\[
\|(1+|y|)\mathcal D_S T\|_{L^\infty_{\theta,y}}
\le C_3 M^{3/5}\delta^{2/5}.
\]

This can be used to control the change of the Type I envelope when a computed stress is approximated in \(Y\), provided both stresses have a uniform pointwise bound. It compares responses at a common period. Changing the period also changes the phase shift at radii that tend to infinity.

For the proof, \(|\nabla\mathcal O_{\sigma^2}(z)|\lesssim(\sigma+|z|)^{-4}\) for the projected heat kernel. The representation by the Gaussian and two derivatives of the integral of Gaussians over heat parameters from \(\sigma^2\) to infinity reduces this to the Gaussian derivative bounds and an elementary integration. For \(0<\sigma\le1\), convolution with \((1+|z|)^{-2}\) is bounded by \(C\sigma^{-1}(1+|y|)^{-2}\). On the ball around \(y\) of radius \(|y|/2\), bound the stress weight by \(C(1+|y|)^{-2}\) and use the kernel's \(L^1\) norm. Outside this ball split into \(|z|\le2|y|\) and \(|z|>2|y|\), where the two integrals are \(O(|y|^{-3})\) when \(|y|\ge2\). For \(|y|\le2\) use the \(L^1\) bound.

An explicit bound for the response on the stress envelope alone is \(128\pi M\), using the Euclidean velocity norm and the Frobenius stress norm. For this bound, let \(k_\sigma(d)\) be the operator norm of contraction against \(\nabla\mathcal O_{\sigma^2}(d)\). The first Gaussian derivative contributes at most \(2/(\sqrt\pi\sigma)\) to \(\int k_\sigma\). The Gaussian third derivative has integrated norm bounded by \((4+3\sqrt3)/(\sqrt\pi t^{3/2})\) at heat time \(t\), by its explicit cubic and linear terms and the Gaussian first and third radial moments. Integrating in heat time gives \(\int k_\sigma\le(10+6\sqrt3)/(\sqrt\pi\sigma)<12/\sigma\). For the pointwise tail, the first derivative contributes at most \(2\max_{x>0}x^{5/2}e^{-x}/(\pi^{3/2}|d|^4)<(1/2)|d|^{-4}\). Integrating the absolute cubic and linear terms of the third derivative over all positive heat times contributes at most \((15+9\sqrt3)/(4\pi|d|^4)\). Thus \(k_\sigma(d)\le3|d|^{-4}\) away from zero.

For \(u=|x|\ge2\) use the \(L^1\) bound on \(|d|<u/2\), giving \(48\sigma^{-1}(1+u)^{-2}\) after convolution with the stress weight. On the complement use \((1+|x-d|)^{-2}\le|x-d|^{-2}\). Polar integration gives

\[
\int_{|d|\ge u/2}\frac{3,dd}{|d|^4|x-d|^2}
=\frac{6\pi}{u^3}\int_{1/2}^\infty q^{-3}\log\frac{1+q}{|1-q|}\,dq
=\frac{6\pi}{u^3}\left(2+\tfrac32\log3\right).
\]

The last integral has antiderivative \(-q^{-1}+\tfrac12(1-q^{-2})\log((1+q)/|1-q|)\) on both sides of one, with the same limit at one. Since \((1+u)^2/u^3\le9/8\) in this range, the total convolution is at most \(128\sigma^{-1}(1+u)^{-2}\). For \(u\le2\), the entire convolution follows from \(12/\sigma\) and \((1+u)^2\le9\). In the scaled stress response, set \(a=e^{-v/2}\). After multiplication by \(1+r\), the remaining scalar integral is

\[
2(1+r)\int_0^1 \frac{1}{(1+ar)^2\sqrt{1-a^2}}\,da\le\pi.
\]

The inequality follows because \((1+ar)^{-2}\) is decreasing and \((1-a^2)^{-1/2}\) is increasing, so the integral of the product is at most the product of the integrals. The two integrals are \((1+r)^{-1}\) and \(\pi/2\). This proves the explicit envelope bound, uniform at all periods.

In the integral for \(\mathcal D_ST\), write \(a=e^{-v/2}\), \(\sigma=(1-e^{-v})^{1/2}\), and \(R=1+|y|\). After scaling the heat kernel, the integrand is \(a(\nabla\mathcal O_{\sigma^2}*T)(a y)\). Multiplying the pointwise convolution bound by \(R\) gives \(CM\sigma^{-1} h(v-2\log R)\), where \(h(w)=e^{-w/2}(1+e^{-w/2})^{-2}\le e^{-|w|/2}\) up to an absolute factor. Also \(\|\nabla\mathcal O_{\sigma^2}\|_2\le C\sigma^{-5/2}\) by heat scaling.

For \(0<v\le1\), the pointwise bound is at most \(CMR^{-1}v^{-1/2}\) since \(a\) stays bounded below. Thus the part \(v<\epsilon\le1\) costs at most \(CMR^{-1}\sqrt\epsilon\). For \(\epsilon\le v\le1\), Cauchy–Schwarz in space and then in \(v\) gives at most \(C_I R\delta\epsilon^{-3/4}\), because \(\int_\epsilon^1 v^{-5/2}dv\le C\epsilon^{-3/2}\) and the phase interval crosses a uniformly bounded number of full periods. Put \(q=\delta/M\) for \(0<\delta<M\). If \(qR^2<1\), choose \(\epsilon=(qR^2)^{4/5}\). Both terms are then bounded by \(C_I M q^{2/5}R^{-1/5}\). If \(qR^2\ge1\), use the pointwise estimate on the whole range \(0<v\le1\) to get \(CM/R\le CMq^{1/2}\).

For \(v\ge1\), the range \(v<2\log R-L\) costs at most \(CM e^{-L/2}\) by the bound on \(h\). On the rest let \(v_0=\max(1,2\log R-L)\). The weighted prefactor \(Ra\) is at most \(e^{L/2}e^{-(v-v_0)/2}\), and \(\sigma\) is bounded below. Divide \(v\ge v_0\) into intervals of length \(S\). The spatial and temporal Cauchy–Schwarz estimates now give \(C_I e^{L/2}\delta\) after summing the exponential over the intervals. Taking \(L=\log(1/q)\) makes both contributions \(O_I(Mq^{1/2})\). This proves the stated bound since \(q^{1/2}\le q^{2/5}\). The integrable pointwise envelope handles \(\delta\ge M\), and \(\delta=0\) means the input vanishes.

The exponent \(2/5\) is sharp for general bounded stresses, even at a fixed period. Choose a smooth tensor \(F(d,z)\), compactly supported in \(1<d<2\) and bounded \(z\), for which a component of \(\int_1^2(\nabla\mathcal O_d*F(d))(0)\,dd\) is nonzero. Such a tensor exists because the kernel of \(e^{d\Delta}\mathbb P\operatorname{div}\) is nonzero on symmetric tensors. Use the periodic stress defined in one period by \(T_\varepsilon(-v/S,z)=F(v/\varepsilon^2,z/\varepsilon)\) for \(0\le v<S\). It has \(M\) bounded and bounded away from zero, and \(\delta\) proportional to \(\varepsilon^{5/2}\). At \((\theta,y)=(0,0)\), the first heat integral over \(\varepsilon^2<v<2\varepsilon^2\) equals \(\varepsilon\) times an integral converging to the nonzero chosen component, by heat scaling. The later phase repeats have total size \(O_S(\varepsilon^5)\) from the spatial support volume, phase support length, bounded heat kernel derivative and summable factor \(e^{-v/2}\). The output therefore has size at least a constant times \(\delta^{2/5}\).

### One stress iteration upgrades a small velocity defect

For trials \(U_j\) in the velocity compactness test, let \(V_j=-\mathcal D_{S_j}(U_j\otimes U_j)\) and \(e_j=U_j-V_j\). The \(V_j\) are solenoidal and have a uniform Type I pointwise envelope by the preceding bound. If \(\|\rho e_j\|_2\to0\), the velocities are close in \(L^2\) on every fixed ball. Hence

\[
T_j=V_j\otimes V_j-U_j\otimes U_j\longrightarrow0
\quad\text{in }Y.
\]

On a fixed ball this follows from the uniform velocity bounds and the local convergence. Outside the ball, the uniform stress envelope gives a squared \(Y\) tail bounded by \(C\int_R^\infty r^2(1+r)^{-4}\,dr\), which tends to zero. The new velocity defect is exactly \(\mathcal D_{S_j}T_j\). Its Type I pointwise norm tends to zero by the preceding stress estimate, and the lower bound on \(\|\rho U_j\|_2\) transfers to \(\|\rho V_j\|_2\). Thus one explicit iteration converts the weaker defect test into a sequence of approximate zeros in the phase-adjusted pointwise space below. [Pointwise certificate](WeightedVelocityCertificate.md#a-pointwise-certificate-without-truncating-the-velocity)

There is also a rate. If \(d_j=\|\rho e_j\|_2\le1\), the ball of radius \(R\ge1\) gives \(\|\rho_1 e_j\|_2\le C(Rd_j+R^{-1/2})\) by splitting into the ball and its complement. Taking \(R=d_j^{-2/3}\) gives \(\|T_j\|_Y=O_C(d_j^{1/3})\) using the product estimate. The improved pointwise bound makes the new defect \(O_{C,I}(d_j^{2/15})\).

### An obstruction at an exposed Fourier mode

Suppose a smooth exact profile has finite support in the azimuthal and temporal Fourier indices and has the Type I decay with its first spatial derivatives. An exposed nonzero index \(k=(m,n)\) cannot have a purely horizontal nonzero coefficient. Here exposed means that a real linear functional on pairs of indices attains its unique positive maximum at \(k\). The coefficient at \(2k\) of the linear terms vanishes, and the only product contributing to the convection there is that of the coefficient at \(k\) with itself.

Write the coefficient at \(k\) in cylindrical components as \((a(r,z),b(r,z),0)\) before its Fourier factor. Its convection at \(2k\) has zero vertical component. The momentum equation makes it a pressure gradient, so that gradient is independent of \(z\). Decay of the convection as \(|z|\to\infty\) at fixed \(r>0\) makes it vanish. Solenoidality and the radial convection equation then give

\[
r\partial_ra+a+im b=0,
\qquad
ra\partial_ra+imab-b^2=-a^2-b^2=0.
\]

On a nonzero radial interval at fixed \(z\), \(b=ia\) or \(b=-ia\), and the choice is constant by continuity. The first equation gives \(a=c(z)r^{m-1}\) or \(a=c(z)r^{-m-1}\) there. A nonzero such interval cannot end at a positive finite radius, since the power has nonzero value there. Each power is ruled out by boundedness at the axis or decay as \(r\to\infty\), including the constant power at \(|m|=1\). Hence both components vanish. This rules out an exact solution in any finite harmonic trial space whose exposed modes are required to be horizontal. A nonzero exact profile may have vertical components in extremal modes, or infinitely many modes.

### Meridional and circular polarizations

For an exposed index \((m,n)\) with \(m\ne0\), an azimuthal component is also necessary. In fact, if \(b=0\), the azimuthal component of self-convection is zero. Its pressure coefficient at \(2m\) therefore vanishes, and both remaining components of self-convection must vanish. Where \(a\ne0\), put \(h=c/a\), with \(c\) the vertical component, and set \(D=\partial_r+h\partial_z\). The two convection equations give \(Da=Dh=0\). Solenoidality then gives \(h_z=-1/r\). Differentiating \(Dh=0\) in \(z\) yields \(2/r^2=0\) on this open set. Thus \(a=0\) everywhere. Solenoidality makes \(c\) constant in \(z\) at each \(r>0\), and decay gives \(c=0\).

The gradient condition alone does allow a nonzero exposed coefficient with all three components. Write \(w=x_1+ix_2\), \(Z=z+i|w|^2/2\), and \(d=(1,i,-iw)\). Choose a nonzero nonnegative smooth \(\chi\) supported in \((1,2)\), and set

\[
B(Z)=\int_1^2\chi(\xi)e^{i\xi Z}\,d\xi,
\qquad
V_m=w^{m-1} B(Z)d,\qquad m\ge1.
\]

Here \(d\cdot\nabla w=d\cdot\nabla Z=0\) and \(\nabla\cdot d=0\). It follows that \(\nabla\cdot V_m=0\) and \((V_m\cdot\nabla)V_m=0\). The field is Schwartz. Each Cartesian derivative is a polynomial times a finite sum of the same integrals with powers of \(\xi\), and integration by parts in \(\xi\) gives arbitrary decay in \(z\) while retaining Gaussian decay in \(|w|\). In cylindrical components \(V_m\) has just azimuthal index \(m\), with \(b=ia\) and \(c=-ira\). Adding its conjugate with the opposite temporal phase gives a real finite pair for which the self-interactions at the doubled indices vanish. The mean interaction and the original harmonic equations still have to be satisfied.

An exposed circularly polarized coefficient can have **no nonzero homogeneous leading trace** under a smooth decaying tail expansion. To see this, consider a homogeneous coefficient \((a,b,c)\) of degree \(-\alpha\), with \(\operatorname{Re}\alpha>0\), \(m\ne0\), and \(b=i\kappa a\) for \(\kappa\in\{1,-1\}\). Assume the leading limit locally in \(C^1\) away from the origin. Its self-convection \(F\) is still a gradient at \(2m\). Indeed, after scaling the velocity and differentiating its products, the pressure coefficient is recovered locally as \(p=rF_\phi/(2im)\), so the gradient equations pass to the limit in distributions. In this polarization the cylindrical convection formula gives \(F_\phi=i\kappa F_r\). Consequently \(\partial_r p=2m\kappa p/r\). At any fixed \(z\ne0\), smoothness at the axis and decay at large \(r\) rule out both signs of this nonzero power. Continuity then gives \(p=0\) for all \(r>0\).

On \(\{a\ne0\}\) the radial and axial convection equations are now \(Da=(m\kappa-1)a/r\) and \(Dc=m\kappa c/r\). Solenoidality gives \(h_z=0\), while these convection equations imply \(Dh=h/r\). Hence \(r h_r=h\). Homogeneity gives \((r\partial_r+z\partial_z)h=0\), so \(h=0\) wherever it is defined. On the open set \(\{c\ne0\}\) one therefore has \(a=b=0\) and \(c_z=0\). For each fixed \(r>0\) the constant on any nonzero vertical interval cannot end at a finite \(z\), and decay excludes the remaining possibility. This proves \(c=0\). For fixed \(z\ne0\) the radial equation for \(a\) would give a nonzero multiple of \(r^{m\kappa-1}\) on the whole ray, again incompatible with smoothness at its axis and decay at infinity. Continuity gives zero on \(z=0\) as well. This condition concerns the leading trace of the exposed index. The Schwartz construction has zero trace and shows why that qualification is needed.

### A closed set of wave interactions and its linear obstruction

In one rigidly rotating finite branch, suppose every positive harmonic has the form \(f(w,Z)d\) above, with its negative harmonic supplied by conjugation. All positive-against-positive convective terms vanish, because \(d\cdot\nabla\) annihilates both the coefficients and \(d\). The same holds for the negative harmonics. Products of opposite signs stay within the band of retained indices, and multiplying by the steady axisymmetric mean preserves each index. Thus convection generates no harmonics above the band, even with several positive waves. The highest positive mode receives convection solely from its two interactions with the mean.

The displayed Schwartz family still cannot furnish that highest harmonic in an exact profile, with \(\chi\ge0\) supported in \((1,2)\). Let \(U_0\) be the mean, assume \(|\nabla^j U_0(y)|\lesssim(1+|y|)^{-1-j}\) for \(j=0,1,2\), and write \(M_0(r)=\int\chi(\xi)e^{-\xi r^2/2}\,d\xi>0\). Before integrating in \(\xi\), the mode is a vector polynomial of degree at most \(m\) in the horizontal variables times \(e^{i\xi z-\xi r^2/2}\). In its curl, the highest-degree horizontal polynomial in the second Cartesian component is \(-i\xi x_1 w^m\). It comes from differentiating the Gaussian in \(-\partial_{x_1}V_3\). Applying \(-\Delta+\tfrac12 y\cdot\nabla\) to this term at \(y=(r,0,0)\) gives the leading expression

\[
i r^{m+3}\int\chi(\xi)\left(\xi^3+\frac\xi^2{2}\right)e^{-\xi r^2/2}\,d\xi.
\]

Each time-frequency, constant, and other differentiated term has size \(O(r^{m+2}M_0(r))\) there, uniformly for \(\xi\) in the support. The leading expression has magnitude at least \(\tfrac32 r^{m+3} M_0(r)\). The curl of the two mean interactions is bounded by a constant times \(|U_0||\nabla^2 V|+|\nabla U_0||\nabla V|+|\nabla^2 U_0||V|\) at the same points. Direct differentiation gives \(|\nabla^j V(r,0,0)|\lesssim r^{m+j}M_0(r)\) for \(r\ge1\) and \(0\le j\le2\). The interactions are therefore only \(O(r^{m+1}M_0(r))\). Curl eliminates pressure, so the leading term cannot be canceled for sufficiently large \(r\). This excludes the specified finite polarized branch even though its nonlinear interactions do not generate higher modes. The argument uses Gaussian radial decay and the nonnegative spectral density for the highest wave.

### Radial component of an exposed leading trace

A smooth first nonzero homogeneous coefficient of an exposed index cannot be tangent to every centered sphere, even at a degree of faster decay than the leading Type I trace. Write such a candidate as \(r^{-\alpha}v(\vartheta,\varphi)\), using spherical radius \(r\) and assuming \(\operatorname{Re}\alpha>0\). Its self-convection is still a gradient at azimuthal index \(2m\) by rescaling the exposed equation. For \(m\ne0\) this follows from recovery of the pressure through its azimuthal derivative. More generally the limit is curl-free on the punctured space and therefore has a potential there. Integrating its radial component fixes the degree \(-2\alpha\) of the potential up to a spatial constant, since \(\operatorname{Re}\alpha>0\).

The tangential field \(v\) is divergence-free on the sphere. Write \(v=J\nabla_{\mathbb S^2}\Psi\), where \(J\) rotates tangent vectors by a right angle and \(\Psi=\psi(\vartheta)e^{im\varphi}\). With the orientation \(\sin\vartheta\,d\vartheta\wedge d\varphi\), this gives components \((-\Psi_\varphi/\sin\vartheta,\Psi_\vartheta)\). Smoothness and a nonzero azimuthal index imply \(\psi\) vanishes at both poles.

Write \(Q=v\cdot v\), using the complex bilinear product. The radial component of self-convection is \(-r^{-2\alpha-1}Q\), so the scalar whose gradient equals self-convection has spherical coefficient \(Q/(2\alpha)\). On the sphere \(\nabla_vv\) as a one-form equals \(-\Delta_{\mathbb S^2}\Psi\,d\Psi+\frac12 dQ\). The tangential gradient equation is therefore

\[
\Delta_{\mathbb S^2}\Psi\,d\Psi=\frac{\alpha-1}{2\alpha}dQ.
\]

If \(m=0\), then \(v=b(\vartheta)e_\varphi\). The tangential gradient equation in components is \((b^2)'/(2\alpha)=-b^2\cot\vartheta\). A nonzero interval would give \(b^2\) proportional to \(\sin^{-2\alpha}\vartheta\), which cannot end at an interior zero and is unbounded at the poles. For \(m\ne0\) and \(\alpha=1\), the one-form equation forces \(\Delta_{\mathbb S^2}\Psi=0\) where \(\psi\ne0\), since the azimuthal derivative is nonzero there. It holds on the interior zero set and its boundary as well. Harmonicity on the sphere gives zero in mode \(m\).

For \(m\ne0\) and \(\alpha\ne1\), evaluating the equation on \(v\) gives \(v(Q)=0\). On any polar interval where \(\psi\ne0\), writing \(Q=q(\vartheta)e^{2im\varphi}\) gives \(\psi q'=2\psi' q\), hence \(q=c\psi^2\) with a constant \(c\). Put \(g=\psi'/\psi\). The squared bilinear velocity and the tangential equation respectively give

\[
g^2=c+\frac{m^2}{\sin^2\vartheta},
\qquad g'+\cot\vartheta\,g=\gamma,
\qquad \gamma=-\frac{c}{\alpha}.
\]

Integrating the second equation gives \(\sin\vartheta\,g=C-\gamma\cos\vartheta\). Squaring and comparing polynomial coefficients in \(\cos\vartheta\) yields \(C^2=c+m^2\), \(C\gamma=0\), and \(\gamma^2=-c\). If \(c\ne0\), these identities give \(c=-m^2\) and \(\alpha=\pm m\). The decaying choice has \(\alpha=|m|\), which gives \(g=-|m|\cot\vartheta\) and \(\psi\) proportional to \(\sin^{-|m|}\vartheta\). If \(c=0\), then \(g=\pm m/\sin\vartheta\) and \(\psi\) is a nonzero multiple of \(\tan(\vartheta/2)^{\pm m}\). A nonzero interval cannot end at an interior polar angle, because each formula remains finite and nonzero there. Neither type of solution is smooth at both poles. In particular a purely toroidal exposed harmonic with a decaying homogeneous expansion must have zero first coefficient, even if its degree is below \(-1\).

Shvydkoy's Proposition 4.1 classifies real tangential homogeneous Euler flows. The exposed coefficient here has a complex bilinear self-interaction and may have a complex degree. [Real homogeneous Euler classification](https://arxiv.org/pdf/1510.03378#page=9)

### An ordinary differential equation for a steady exposed trace

For degree exactly \(-1\), there is a local reduction when the trace has a radial component. Write it as \(r^{-1}(f\,e_r+v)\) and use the pressure sign in the Euler equation \((V\cdot\nabla)V+\nabla p=0\). In the conformal polar coordinate \(\tau=\log\tan(\vartheta/2)\), set \(\mu=\cos\vartheta\), \(G=1-\mu^2\), and write \(v^\flat=(A\,d\tau+B\,d\varphi)e^{im\varphi}\). The unit sphere metric is \(G(d\tau^2+d\varphi^2)\) and \(\partial_\tau=-G\partial_\mu\). Denote the azimuthal coefficients of the radial field, tangential vorticity and scalar \(v\cdot v+2p_0\) by \(f\), \(\zeta\) and \(H\), where \(p_0\) is the spherical pressure. The coefficients of the spherical equations are

\[
A_\tau+imB=-Gf,\qquad G\zeta=B_\tau-imA,\qquad
H_\tau=2\zeta B,\qquad imH=-\zeta A,\qquad
G^{-1}(A f_\tau+imB f)=f^2+H.
\]

On an interval with \(H\ne0\), choose \(\eta\) with \(\eta^2=H\), and put \(S=A/\eta\). The relations for \(H\) give \(B=-S\eta_\tau/(im)\), so divergence gives \(f=\eta S_\mu\). The radial equation reduces to \(-S S_{\mu\mu}=S_\mu^2+1\). Since \(m\ne0\), the relation \(imH=-\zeta A\) also gives \(S\ne0\). Thus

\[
S^2=c_0+c_1\mu-\mu^2,
\qquad
\frac{d}{d\mu}\left(G S\frac{d\eta}{d\mu}\right)
=m^2\left(\frac{S}{G}-\frac{1}{S}\right)\eta.
\]

The second equation follows by substituting \(A=S\eta\) and \(B=-S\eta_\tau/(im)\) into the vorticity formula. In the case that this representation extends through the whole polar interval with a nonvanishing \(S\) smooth up to the poles, the polar boundary condition is \(\eta=O(G^{|m|/2})\) with \(\eta'=O(G^{|m|/2-1})\). These rates follow, for example, from \(\eta=A/S\) and smoothness of the original azimuthal harmonic. Integrating against \(\overline\eta\) then gives

\[
\int_{-1}^1\left[G S|\eta'|^2+m^2\left(\frac{S}{G}-\frac1S\right)|\eta|^2\right]d\mu=0.
\]

The imaginary part excludes a nonzero solution whenever \(\operatorname{Im}S\) is strictly of one sign on the open interval. Its integrand is \(\operatorname{Im}S\) times \(G|\eta'|^2+m^2(G^{-1}+|S|^{-2})|\eta|^2\). For real nonvanishing \(S\), choose its sign positive. Then \(S^2-G=c_0-1+c_1\mu\) is positive at both poles and hence throughout, and the real identity excludes a nonzero solution. [Spherical form of homogeneous Euler, Section 2.1](https://arxiv.org/pdf/1510.03378#page=3)

#### Passing through zeros of the Bernoulli coefficient

Write \(q=S^2\). On a component of \(H\ne0\) there are the identities \(A^2=qH\), \(f=\eta S'\), and \(GS\eta'=imB\), where a prime is a derivative in \(\mu\). At an interior endpoint where \(H=0\), \(\eta\) tends to zero. At a pole where \(q\ne0\), \(\eta=A/S\) tends to zero by polar smoothness. If \(q\) has a simple or double zero at that pole, use \(\eta=f/S'\) instead, since \(f=O(G^{|m|/2})\) and \(S'\) is bounded away from zero there. In each case the boundary term \(GS\eta'\overline\eta=imB\overline\eta\) tends to zero. This suffices to use the sign of the imaginary integrand even on a proper component, by integrating over compact subintervals first.

The polynomial \(q\) persists across an interior endpoint \(\mu_0\) if \(q(\mu_0)\ne0\). Indeed, \(\eta=A/S\) extends smoothly to the endpoint and the regular second-order equation forces \(\eta'(\mu_0)\ne0\) for a nonzero solution with \(\eta(\mu_0)=0\). Then \(A\) has a simple zero and \(H\) a double zero, so \(H\ne0\) on the other side sufficiently close to \(\mu_0\). The smooth quotient \(A^2/H\) agrees on both sides in value and first derivative at \(\mu_0\), fixing both coefficients of the polynomial \(q\). Its zeros of \(H\) cannot accumulate inside a regular interval for this ordinary differential equation.

If \(q\) has a simple interior zero, set \(g=\eta/S=2f/q'\), smooth up to the endpoint. In this variable the equation is

\[
\left(Gqg'+\tfrac12 Gq'g\right)'=m^2(q/G-1)g.
\]

In the one-sided distance \(t\) to the endpoint it takes the form \(t g''+(3/2+O(t))g'+O(1)g=0\). The integrating factor for \(g'\) is \(t^{3/2}\) times a bounded positive-modulus factor. Since \(g'\) is bounded, integrating from zero gives \(|g'(t)|\le C\sup_{0\le v\le t}|g(v)|\). If \(g\) also vanished at zero, a second integration would force \(g=0\) on a short interval. Hence the nonzero solution has \(g(\mu_0)\ne0\). Both \(A=qg\) and \(H=qg^2\) have simple zeros. Again \(A^2/H\) extends smoothly, and matching its value and derivative gives the same \(q\) on the other side.

These continuation facts exclude every real \(q\). A negative value gives a component with \(S\) purely imaginary of constant sign, which is impossible by the imaginary identity. If a positive branch reached a simple interior root, it would continue to a negative branch. A quadratic with leading coefficient \(-1\) and a double real root is nonpositive. It follows that a real branch must use \(q>0\) across the open polar interval, with nonnegative values at the poles. Thus \(q-G\) is affine and nonnegative throughout. The real integral forces \(\eta'=0\) and the polar limit forces its constant value to vanish.

#### A complex sign test at the crossing

For nonreal \(q\), its imaginary part is affine in \(\mu\). If \(\operatorname{Im}q\) has no interior crossing, or crosses the real axis at a strictly negative value of \(q\), \(\operatorname{Im}S\) can be chosen of constant sign on each \(H\ne0\) component. A crossing at \(q=0\) also gives a fixed sign on each side, since \(A=0\) there and \(imH=-\zeta A\) forces \(H=0\). The imaginary identity excludes all these cases.

Suppose the crossing is at \(\mu_0\in(-1,1)\) and \(q(\mu_0)>0\). Put \(L_0=q(\mu_0)-G(\mu_0)\) and \(\varkappa=\operatorname{Re}c_1/\operatorname{Im}c_1\). The square root with \(\operatorname{Re}S>0\) extends over the entire polar interval. For \(a_0=\operatorname{Re}S\), direct multiplication gives

\[
\begin{aligned}
\operatorname{Re}[(1+i\varkappa)S]
 &= \frac{a_0(|q|+G+L_0)}{|q|+\operatorname{Re}q},\\
\operatorname{Re}[(1+i\varkappa)(S/G-1/S)]
 &=\frac{a_0\bigl(|q-G|^2+L_0(|q|+G)\bigr)}
 {G|q|(|q|+\operatorname{Re}q)}.
\end{aligned}
\]

For example, these formulas use \((\operatorname{Im}S)/a_0=\operatorname{Im}q/(|q|+\operatorname{Re}q)\) and \(\varkappa\operatorname{Im}q=\operatorname{Re}q-G-L_0\). If \(L_0\ge0\), the real part of the integral multiplied by \(1+i\varkappa\) is nonnegative, with strictly positive derivative coefficient. The zero boundary term then forces a constant \(\eta\), which vanishes. A branch with \(H\ne0\) can therefore occur only in the remaining crossing regime \(0<q(\mu_0)<1-\mu_0^2\). This test concerns the degree exactly \(-1\) without a logarithmic phase.

#### The identically zero Bernoulli coefficient

If \(H\equiv0\), the two Bernoulli equations give \(\zeta=0\) wherever \((A,B)\ne0\). On the interior of its zero set the vorticity is also zero, and continuity gives it everywhere. Set \(\psi=B/(im)\), so \(A=\partial_\tau\psi\). The divergence and radial equations now read

\[
\partial_\tau^2\psi-m^2\psi=-Gf,\qquad
(\partial_\tau\psi)(\partial_\tau f)-m^2\psi f=G f^2.
\]

On each component where \(f\ne0\) their difference gives
\(\partial_\tau((\partial_\tau\psi)/f)=-2G\). Since \(\partial_\tau\mu=-G\), this gives \(\partial_\tau\psi=(\nu+2\mu)f\) with a complex constant \(\nu\) on that component. On its subintervals where \(b=\nu+2\mu\ne0\), the first equation becomes

\[
\partial_\tau\left(b^{-1/2}\partial_\tau\psi\right)
=m^2 b^{-1/2}\psi .
\]

The boundary term after testing with \(\overline\psi\) is \(b^{1/2} f\overline\psi\). It vanishes at a finite endpoint where \(f=0\) or \(b=0\), and at a polar endpoint by smoothness of the azimuthal harmonic. On each subinterval the linear function \(b\) either stays off the negative real axis, or is real with fixed sign. The branch can therefore be chosen so that \(b^{-1/2}\) lies in an open half-plane through zero, with a fixed phase adjustment for the negative real case. The integral of \(b^{-1/2}(|\partial_\tau\psi|^2+m^2|\psi|^2)\) must vanish, which forces \(\psi=0\). This contradicts \(f\ne0\) by the first equation, so \(f\) vanishes everywhere. The same first equation then gives \(\psi=0\) using its two polar limits. Thus the identically zero \(H\) case has no nonzero smooth trace.

#### Moving the polar equation to the exterior interval

For the remaining complex crossing, the two roots of \(q\) are both in the same open half-plane. In fact, in \(z=\mu-\mu_0\) their product is \(-q(\mu_0)<0\), so if \(z_1\) is one root, the other is \(-q(\mu_0)/z_1\) and has imaginary part of the same sign. The sign of their sum is the sign of \(d=\operatorname{Im}c_1\ne0\). After conjugation if needed, take \(d>0\).

Since \(q\) is nonzero on \([-1,1]\), the same polynomial and the corresponding polar equation extend across the interior zeros of \(H\) as above. In \(\mu=-\tanh\tau\) the equation is

\[
\partial_\tau(S\partial_\tau\eta)=m^2(S-G/S)\eta .
\]

The strip \(0<\operatorname{Im}\tau<\pi/2\) maps into the lower half of the \(\mu\) plane. It is simply connected and \(q\) has no root there, so \(S\) and the linear solution \(\eta\) continue holomorphically through the strip. Choose \(S\) initially with positive real part on the physical interval. On \(\tau=t+i\pi/2\) for real \(t\ne0\), one has \(\mu=-\coth t\) real with \(|\mu|>1\) and \(G<0\). The branch has \(\operatorname{Re}S>0\) on both exterior intervals. To see this, continue from the corresponding polar endpoint \(\mu=\pm1\), where the same branch is analytic and has positive real part. On either exterior interval, \(\operatorname{Im}q=d(\mu-\mu_0)\ne0\), so the real part of the continued square root cannot change sign.

The apparent singularity at \(\tau_0=i\pi/2\) can be removed from the equation for the solution. With \(z=\tau-\tau_0\), \(\mu=-\coth z\) has a simple pole, \(S\) has a simple pole, and \(1-G/q=(q-G)/q=O(z)\) since \(q-G\) is affine in \(\mu\). Write

\[
\frac{\partial_\tau S}{S}=-\frac1z+p(z),\qquad 1-\frac Gq=z\,h(z)
\]

with \(p,h\) analytic at zero. On putting \(\partial_\tau\eta=zv\), the equation becomes the ordinary analytic system
\(\partial_\tau\eta=zv,\ \partial_\tau v=-p(z)v+m^2h(z)\eta\).
Thus both \(\eta\) and \(S\partial_\tau\eta\) have matching finite limits through \(\tau_0\). The boundary terms at \(t=0\) cancel when integrating over the two exterior intervals.

At each polar endpoint \(q\) is nonzero, and the decaying solution is the larger indicial branch in \(e^{-|t|}\), with exponent \(|m|\). Its convergent Frobenius form gives the same exponential decay of \(\eta\) and \(\partial_\tau\eta\) on the shifted line, so the other boundary terms vanish. Testing the equation there against \(\overline\eta\) gives a zero integral with real part

\[
\int_{\mathbb R}\operatorname{Re}S
\left(|\partial_\tau\eta|^2+m^2(1-G/|q|)|\eta|^2\right)\,dt .
\]

This is positive for a nonzero solution since \(G<0\) there. It follows that \(\eta=0\), contradicting a nonzero \(H\) branch. Together with the other crossing cases and the \(H\equiv0\) calculation, this excludes every nonzero smooth homogeneous exposed coefficient of degree \(-1\) at a nonzero azimuthal index, when the coefficient has no logarithmic phase. It leaves exposed coefficients with complex radial degree and periodic profiles without an exposed Fourier mode outside the argument. [Regular singular endpoint theory](https://dlmf.nist.gov/2.7.i)

### Local angular equations with a logarithmic phase

For a trace of complex degree \(-\alpha\) with \(\operatorname{Re}\alpha=1\), put \(\beta=1-\alpha\) and \(d=2-\alpha=1+\beta\). Keep the same spherical variables, azimuthal index \(m\ne0\), azimuthal amplitudes \(A,B\) and radial amplitude \(f\). Write \(|v|_{\mathbb C}^2=(A^2+B^2)/G\) for the bilinear square and \(H=|v|_{\mathbb C}^2+2p_0\). The extra tangential convection term is \(\beta f v\), and the equations become

\[
\begin{aligned}
A_\tau+imB&=-dGf,&G\zeta&=B_\tau-imA,\\
H_\tau/2&=\zeta B-\beta fA,&imH&=-\zeta A-\beta fB,\\
(A f_\tau+imB f)/G&=\alpha(f^2+H)+\beta|v|_{\mathbb C}^2 .
\end{aligned}
\]

The identically zero \(H\) branch is still excluded. For \(\beta\ne0\), on an interval with \(f\ne0\) and \((A,B)\ne0\), the two equations for \(H\) force \(A^2+B^2=0\). Thus \(B=i\sigma A\), \(\sigma=\pm1\), and \(\zeta=-i\sigma\beta f\). The divergence and vorticity equations instead give \(\zeta=-i\sigma d f\), impossible since \(d-\beta=1\). On any open set with \(f\ne0\), both tangential components would then have to vanish identically, which contradicts divergence since \(d\ne0\). With \(f=0\), the tangential field is divergence-free and curl-free on the sphere and vanishes. The case \(\beta=0\) is the zero-\(H\) calculation above.

The full Bernoulli coefficient \(E=f^2+H\) satisfies \(v(E)=2\alpha f E\), with the azimuthal factors included in the derivative. On a patch with \(E\ne0\), let \(\Phi^2=E\) and \(a=A/\Phi\), \(b=B/\Phi\), \(g=f/\Phi\). Set \(\Delta=a^2+b^2-G(1-g^2)\). Cancellation of the logarithmic derivative of \(\Phi\) gives the following normalized system in the polar coordinate \(\mu\), with primes denoting \(\mu\) derivatives:

\[
a'=2g,\qquad
Ga g'=-G(1-g^2)-\beta\Delta,\qquad
Ga b'=-im\Delta+Ggb .
\]

Indeed if \(K=\Phi_\tau/\Phi\), the Bernoulli equation gives \(aK+im b=\alpha Gg\), and substitution in divergence gives \(a_\tau=-2Gg\). Substitution in radial momentum gives \(a g_\tau=G(1-g^2)+\beta\Delta\). For the third equation, use \(G\zeta/\Phi=b_\tau+bK-im a\) and the azimuthal Bernoulli equation to eliminate \(\zeta\) and \(K\). These yield \(a b_\tau=im\Delta-Ggb\).

In particular, with \(h=g-\beta b/(im)\) one obtains

\[
a h'=\tfrac12 a' h-1,\qquad (h/\sqrt a)'=-a^{-3/2}
\]

on a patch where \(a\ne0\). This removes the vorticity and pressure from two of the local relations and retains the complex radial phase in the remaining equation. The global two-pole boundary problem for this system and the branch \(E\equiv0\) are unresolved.

#### Zero total Bernoulli with a real vorticity multiplier

For \(E\equiv0\), Euler gives \(U\times\operatorname{curl}U=0\). Off the zero set of \(U\), write \(\operatorname{curl}U=(\Lambda(\mu)/r)U\), as follows from the radial degree and the common azimuthal index. A smooth trace with \(\beta=i\kappa\), \(\kappa\in\mathbb R\setminus\{0\}\), is impossible under the additional hypothesis that this multiplier is real. No realness is assumed for the velocity itself.

In the same polar coordinates the component equations and divergence of vorticity give

\[
\zeta=\Lambda f,\qquad
\Lambda A=-\beta B+im f,\qquad
\Lambda B=\beta A-f_\tau,\qquad A\Lambda_\tau=G f\Lambda .
\]

On a component where \(f\Lambda\ne0\), put \(a=A/f\) and \(b=B/f\). These relations give \(a\in\mathbb R\setminus\{0\}\), \(a\Lambda'=-\Lambda\) with prime denoting the \(\mu\) derivative, and

\[
b=\frac m\kappa+\frac{i\Lambda a}{\kappa},\qquad
a_\tau=-(1+i\kappa)G-i\kappa(a^2+b^2).
\]

Taking the imaginary part of the second equation gives \(a^2(\Lambda^2-\kappa^2)=M^2\) with \(M^2=m^2+\kappa^2G>0\). In particular \(|\Lambda|>|\kappa|\). The real variable \(y=1/\Lambda\) has fixed sign, and

\[
y'=\varepsilon\frac{\sqrt{1-\kappa^2y^2}}M,\qquad
\frac{f'}f=\frac{m\Lambda+i(\Lambda^2-\kappa^2)a}{\kappa G},
\]

where \(\varepsilon=\operatorname{sign}(a\Lambda)\) is fixed on the component. These identities follow from \(a\Lambda'=-\Lambda\) and \(f_\tau/f=\beta a-\Lambda b\).

At an interior endpoint, a limit of \(y\) strictly between zero and the signed value \(1/|\kappa|\) makes \(f'/f\) bounded and gives a nonzero limit of \(f\), so the component continues. At the threshold \(|y|=1/|\kappa|\), the logarithmic derivative of \(f\) is still bounded because \((\Lambda^2-\kappa^2)a\to0\), but \(A=af\) is then unbounded. If \(y\to0\) at an interior endpoint, its derivative there has nonzero magnitude \(1/M\). The residue of \(f'/f\) at the endpoint has imaginary part \(M^2/(\kappa G)\ne0\). Thus \(f\) has a nonzero finite power with a logarithmic oscillation and cannot extend smoothly. This proves that a component with \(f\Lambda\ne0\) would have to reach both poles.

At either pole, a nonzero limit of \(y\) strictly below the threshold again gives a nonzero imaginary residue in \(f'/f\), now from the simple zero of \(G\). At the threshold, the first equation gives \(|a|\) of order the inverse distance to the pole, as is seen by integrating the derivative of \(\arcsin(|\kappa||y|)\). The equation for \(f\) then has a real exponent of magnitude \(|m|/2\) in that distance. A negative exponent already violates smoothness. A positive one makes \(A=af\) of order one power below the required \(O(G^{|m|/2})\). Therefore \(y\) would have to tend to zero at both poles, contrary to its strict monotonicity. There is no component with \(f\Lambda\ne0\).

On the open set with \(f\ne0\), it follows that \(\Lambda=0\) and the two tangential curl equations give \(A=f_\tau/\beta\), \(B=im f/\beta\). Hence \(f_{\tau\tau}-m^2 f+\beta(1+\beta)Gf=0\). It holds on the interior of the zero set and then everywhere by continuity. Its spherical form is \(\Delta_S(f e^{im\varphi})+\beta(1+\beta)f e^{im\varphi}=0\). The coefficient has nonzero imaginary part, so the Hermitian spherical energy identity gives \(f=0\). The tangential field is then divergence-free and curl-free, and vanishes. The branch with genuinely complex \(\Lambda\) remains open.

For a complex multiplier, there is also a necessary sign change. With \(\operatorname{Re}\alpha=1\), the radial flux of \(U\times\overline U\) has degree \(-2\), so its radial divergence contribution vanishes. The angular divergence identity for this cross product gives

\[
\partial_\tau\operatorname{Im}(B\overline f)
=G\,\operatorname{Im}\Lambda\bigl(|f|^2+(|A|^2+|B|^2)/G\bigr).
\]

On the endpoints of a component with \(f\Lambda\ne0\), the flux on the left vanishes. This follows at a pole from smoothness and at an interior endpoint with \(f=0\) from continuity. If \(f\ne0\) at an interior endpoint, the multiplier is well-defined and smooth there. It must be zero, and the tangential curl equation gives \(B=(m/\kappa)f\) there. Thus if \(\operatorname{Im}\Lambda\) has a fixed sign on the component, the identity forces it to vanish throughout. The real multiplier analysis excludes such a component. Any nonzero smooth zero-\(E\) branch must therefore have both signs of \(\operatorname{Im}\Lambda\) on a component with \(f\Lambda\ne0\).

A local scalar equation for such a component follows by putting \(y=1/\Lambda\). The curl and transport relations give \(a=y/y'\), \(b=m/\kappa+i/(\kappa y')\), with \(y'\ne0\). Substitution into \(a'=1+i\kappa+i\kappa(a^2+b^2)/G\) yields

\[
\kappa G y y''+i(\kappa^2 G+m^2)(y')^2-2m y'
+i(\kappa^2 y^2-1)=0.
\]

Equivalently, \(z=i\kappa y\) satisfies

\[
G(z')^2+\bigl((m/\kappa)z'-1\bigr)^2+z^2
=\frac{i}{\kappa}Gz z''.
\]

The reconstruction uses \(f'/f=(m\Lambda+i(\Lambda^2-\kappa^2)a)/(\kappa G)\). This form makes the branch with a purely imaginary multiplier impossible pointwise, since it would give real \(z\). The general complex boundary problem remains open.

#### Excluding a rational reciprocal multiplier

The zero-\(E\) branch also has no smooth nonzero trace if its \(z=i\kappa/\Lambda\) agrees with a rational function on a component with \(f\Lambda\ne0\). Put \(c=m/\kappa\ne0\) in the scalar equation for \(z\). Rationality extends the equation as a meromorphic identity in \(\mu\). At a real pole of positive order \(k\) in \([-1,1]\), its leading coefficient would require

\[
(G+c^2)k^2=\frac{i}{\kappa}Gk(k+1).
\]

This is impossible since \(G\ge0\) there and the real part on the left is positive. Thus \(z\) is analytic on the entire real polar interval.

At complex infinity, a polynomial leading order \(n\ge2\) would give \(1-n^2=-i n(n-1)/\kappa\), which is impossible. A decaying \(z\) would leave the constant \(1\) from \((cz'-1)^2\). If \(z\) has a finite limit, that limit must be \(z_0=\pm i\), and a first nonconstant term of degree \(-k<0\) would imply \(2=-i k(k+1)/\kappa\). The remaining constant possibilities have \(z'=0\) identically and cannot reconstruct a component with \(f\Lambda\ne0\).

Consequently \(z=b\mu+O(\mu^{-1})\), \(b\ne0\), with the constant coefficient forced to vanish by the term of degree one. For every \(k\ge1\), the contribution of its next Laurent coefficient, at degree \(1-k\) of the equation, has nonzero multiplier \(b(k+1)(2+i k/\kappa)\). The Laurent series is therefore uniquely determined by \(b\). The reflected function \(-z(-\mu)\) solves the same equation with the same leading coefficient, so \(z\) is odd and \(z(0)=0\).

The component can be followed toward zero until it encounters a real zero of \(z\). At an interior point with \(z\ne0\) and \(z'\ne0\), all reconstruction coefficients are bounded and \(f\) keeps a nonzero limit. If \(z'\) vanishes while \(z\ne0\), the scalar equation gives \(1+z^2=(i/\kappa)Gzz''\). Here \(z''\ne0\) by uniqueness of the ordinary equation, since otherwise \(z=\pm i\) would be the constant solution. From \(a=z/z'\) and the reconstruction formula, \(f'/f\) has a simple pole of residue \(1\). Thus \(f\) has a simple zero and \(A=af\) has a nonzero limit. The multiplier is smooth there, defined by the nonzero component \(A\). The scalar ordinary equation is regular at this point and preserves the same rational function across it.

At any real interior zero \(\mu_*\) of \(z\), the equation gives \(z'(\mu_*)=1/(c\mp i\sqrt{G(\mu_*)})\), so that zero is simple. The reconstructed multiplier has residue \(\pm\kappa\sqrt{G(\mu_*)}+im\), and \(a=z/z'\) has a simple zero. Substituting in \(f'/f\) gives a residue with imaginary part \(\kappa\ne0\). The resulting nonzero finite power in \(f\) oscillates logarithmically at \(\mu_*\), contradicting smoothness. This excludes the rational branch and leaves genuinely nonrational multipliers as a possibility.
