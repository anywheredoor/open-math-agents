# A Fourier-space inverse for the retained profile equations

## A pressure-free spherical-harmonic inverse in physical space

Consider the unit-viscosity profile equation with a given right-hand side \(F\),

\[
\big(\partial_s+\tfrac12+\tfrac12 y\cdot\nabla-\Delta\big)V+\nabla P=F,
\qquad \operatorname{div}V=0 .
\]

Set \(R=y\cdot V\), \(Z=y\cdot\operatorname{curl}V\), and \(Y=y\cdot\operatorname{curl}\operatorname{curl} V=-\Delta R\). The last equality uses \(\Delta (y\cdot V)=y\cdot\Delta V+2\operatorname{div}V\). Curl raises the coefficient of \(V\) in the similarity drift by one half, and taking the dot product with \(y\) lowers that coefficient by one half. The Laplacian commutes with the radial dot product on the divergence-free curl fields. It follows that

\[
\begin{aligned}
(\partial_s+\tfrac12+\tfrac12 y\cdot\nabla-\Delta)Z
&=y\cdot\operatorname{curl}F,\\
(\partial_s+1+\tfrac12 y\cdot\nabla-\Delta)Y
&=y\cdot\operatorname{curl}\operatorname{curl}F .
\end{aligned}
\]

The two equations suffice to detect a gradient residual. If both radial curls of the residual vanish, its first curl is solenoidal, is tangent to every sphere, and has vanishing surface curl. Its surface divergence vanishes by the spatial divergence equation. The sphere has no nonzero tangent field with vanishing divergence and curl, so the first curl of the residual is zero. A smooth curl-free residual in \(\mathbb R^3\) is a gradient.

Expand \(Z,Y\) in spherical harmonics of degree \(l\ge1\), and in phase Fourier modes. The constant spherical mode vanishes because each is the radial product of a solenoidal field. A scalar mode has the radial operator

\[
L_{\eta,l,\kappa}
=-\partial_r^2-\frac2r\partial_r+\frac{l(l+1)}{r^2}
   +\frac r2\partial_r+\eta+i\kappa ,
\]

with \(\eta=1/2\) for \(Z\) and \(\eta=1\) for \(Y\). A rigid rotation is included because the radial dot product commutes with rotation, and its generator gives a real \(\kappa\) on each azimuthal mode. For \(w_\eta=(1+r^2)^{-\eta}\),

\[
\frac{L_{\eta,l,0}w_\eta}{w_\eta}
=\frac{l(l+1)}{r^2}+
\frac{\eta(7+(3-4\eta)r^2)}{(1+r^2)^2}.
\]

In particular \(L_{1/2,l,0}w_{1/2}\ge l(l+1)w_{1/2}/(1+r^2)\) and \(L_{1,l,0}w_1\ge(l(l+1)-1)w_1/(1+r^2)\). The imaginary term drops out of the scalar absolute-value inequality. Comparing a bounded regular solution with a multiple of \(w_\eta\) gives

\[
\begin{aligned}
|Z_l(r)|&\le \frac{M_Z}{l(l+1)}(1+r^2)^{-1/2},
&\quad |(y\cdot\operatorname{curl}F)_l(r)|&\le M_Z(1+r^2)^{-3/2},\\
|Y_l(r)|&\le \frac{M_Y}{l(l+1)-1}(1+r^2)^{-1},
& |(y\cdot\operatorname{curl}\operatorname{curl}F)_l(r)|&\le M_Y(1+r^2)^{-2}.
\end{aligned}
\]

The comparison is uniform in \(\kappa\). At the origin use the vanishing of a smooth positive-degree scalar mode. At infinity compare first with an added \(\delta(3+r^2)\), whose real image under \(L_{\eta,l,0}\) is positive since \(l(l+1)\ge2\) and \(\eta\ge0\). Indeed \(r^2+6/r^2>4\). A positive interior maximum of the difference is then impossible, and \(\delta\) tends to zero. The comparison also bounds the solutions on finite intervals with zero endpoints and gives a bounded inverse by exhaustion. Alternatively the Gaussian semigroup for \(\Delta-y\cdot\nabla/2\) commutes with rotations and can be integrated in time against \(e^{-(\eta+i\kappa)t}\) for \(\eta>0\). This gives the bounded solution with the required regularity at zero and the comparison bound.

For a spherical harmonic \(\mathscr H_l\), reconstruct the corresponding velocity coefficient as

\[
V_l=\frac{R_l}{r}\mathscr H_l\,e_r+
\frac{(rR_l)'}{r\,l(l+1)}\nabla_{S^2}\mathscr H_l
-\frac{Z_l}{l(l+1)}e_r\times\nabla_{S^2}\mathscr H_l .
\]

This formula has zero divergence and the given radial vorticity. Its scalar radial product uses the bounded inverse of \(-\Delta\) on degree \(l\),

\[
R_l(r)=\frac1{2l+1}\left[
r^{-l-1}\int_0^r a^{l+2}Y_l(a)\,da
+r^l\int_r^\infty a^{1-l}Y_l(a)\,da\right].
\]

For example, if \(|Y_l|\le M/(1+r^2)\), the bound \(M/r^2\) inside these integrals gives \(|R_l|\le M/[l(l+1)]\) and \(|rR_l'|\le 2M/(2l+1)\). For \(l\ge2\), using \(M/r\) gives \(|R_l/r|\le M/[(l-1)(l+2)]\) and \(|R_l'|\le M((l+1)/(l+2)+l/(l-1))/(2l+1)\). For \(l=1\) the original \(M/(1+r^2)\) bound gives a finite bound on both of the latter quantities by splitting the integrals at \(r=1\). Thus both reconstruction terms have explicit weighted pointwise coefficient bounds. This controls the free inverse of a certified residual directly in physical space. The nonlinear source coefficients contain derivatives of the trial, so a fixed-point proof must still control their changes uniformly over a neighborhood and sum the retained and discarded spherical degrees.

### Projecting the radial force without radial derivatives

There is also a direct equation \(L_{0,l,\kappa}R_l=G_l\), where \(G=y\cdot\mathbb PF\) and \(\mathbb P\) is the Leray projection. The pressure may be eliminated using only the undifferentiated spherical vector coefficients of \(F\). Write those coefficients at the harmonic \(\mathscr H_l\) as \(f_r,f_g,f_h\) in the radial, gradient, and crossed-gradient directions. The crossed-gradient coefficient of \(\operatorname{curl}F\) is \([(r f_g)'-f_r]/r\), so

\[
-\Delta G_l=\frac{l(l+1)}r\big[f_r-(r f_g)'\big]
\]

with the scalar Laplacian on degree \(l\). Applying the radial Green formula and integrating the two \(f_g\) terms by parts gives

\[
G_l(r)=\frac{l(l+1)}{2l+1}\left[
r^{-l-1}\int_0^r a^{l+1}\big(f_r+(l+1)f_g\big)\,da
+r^l\int_r^\infty a^{-l}\big(f_r-lf_g\big)\,da\right].
\]

The two boundary terms at \(a=r\) cancel. For smooth decaying \(F\) the radial mode of the Leray projection agrees with this expression, because any difference solves the homogeneous scalar harmonic equation, and regularity at zero and the \(L^2\) bound on \(\mathbb PF\) rule out both solutions \(r^l,r^{-l-1}\). The toroidal forcing in the \(Z_l\) equation is already \(-l(l+1)f_h\) and also uses only undifferentiated vector coefficients.

For \(l\ge2\), if \(|f_r|+\sqrt{l(l+1)}|f_g|\le M(1+r^2)^{-3/2}\), the bounds \(M/r^3\) and \(M/r\) in the integrals give \(|G_l(r)|\le C M/(1+r^2)\) with absolute \(C\). The degree \(l=1\) integral from zero to \(r\) could have logarithmic growth at infinity for a general \(O(r^{-3})\) force. When \(F=-\operatorname{div}T\) with \(T=O(r^{-2})\), this integral is bounded by the flux of \(T\) across the sphere. Indeed, for \(\mathscr H_1=b\cdot e_r\), integration against the constant vector \(b\) over a sphere selects a multiple of \(f_r+2f_g\). Integration in radius then gives the integral of \(b\cdot F\) on the ball, which equals the stress flux. This supplies the \(O(r^{-2})\) bound on \(G_1\) at infinity in the Navier–Stokes case, including the angular degree where a direct absolute bound would lose a logarithm. Once \(|G_l|\le M_l/(1+r^2)\) is available, comparison with the constant \(M_l/[l(l+1)]\) gives the same global bound on \(|R_l|\), uniformly in phase frequency.

For a stress divergence the entire formula can use the stress without differentiating it. Normalize \(\mathscr H_l\) in \(L^2(S^2)\) and let
\(H_{\mathrm{in}}(y)=r^l\overline{\mathscr H_l(\Omega)}\) and
\(H_{\mathrm{out}}(y)=r^{-l-1}\overline{\mathscr H_l(\Omega)}\).
The first force integral in \(G_l\) is \(l^{-1}\int_{B_r} F\cdot\nabla H_{\mathrm{in}}\), and the second is \(-(l+1)^{-1}\int_{B_r^c} F\cdot\nabla H_{\mathrm{out}}\). Substitute \(F=-\operatorname{div}T\) and integrate by parts. The normal stress terms cancel across the sphere, leaving

\[
\begin{aligned}
G_l(r)={}&\frac{l+1}{2l+1}r^{-l-1}\int_{B_r} T:D^2H_{\mathrm{in}}
-\frac{l}{2l+1}r^l\int_{B_r^c} T:D^2H_{\mathrm{out}}\\
&-\int_{S^2} (T(r\Omega)\Omega)_T\cdot\nabla_{S^2}\overline{\mathscr H_l(\Omega)}\,d\Omega .
\end{aligned}
\]

Here the subscript \(T\) denotes the component tangent to the sphere. For \(l=1\), \(D^2H_{\mathrm{in}}=0\), making the cancellation of the logarithm explicit. For scalar isotropic stress \(T=a(y)I\), both Hessian contractions vanish by harmonicity and the tangential trace vanishes as well. The formula gives a direct radial-force computation from \(V\otimes V\) on the interior and exterior of each sphere.

The contraction is local in spherical degree. For each Cartesian matrix entry of \(T\), the inner Hessian selects degree \(l-2\), and the outer Hessian selects degree \(l+2\). This follows from harmonicity and the homogeneities \(l-2\) and \(-l-3\). The boundary test uses \(\Omega_i(\nabla_{S^2}\mathscr H_l)_j=\Omega_i\partial_j(r^l\mathscr H_l)|_{r=1}-l\Omega_i\Omega_j\mathscr H_l\). Both terms have degrees among \(l-2,l,l+2\), since multiplication by a coordinate takes a degree \(d\) harmonic to degrees \(d-1,d+1\). For a homogeneous harmonic polynomial \(P_d\) this last decomposition follows by subtracting \(r^2\partial_i P_d/(2d+1)\) from \(y_iP_d\) to make the result harmonic. Thus the exact radial stress projection couples just these three degrees of each Cartesian stress component for each \(l\).

The Hessian factors in the volume integrals are explicit. On the unit sphere their squared \(L^2\) norms are \(l(l-1)(2l+1)(2l-1)\) and \((l+1)(l+2)(2l+1)(2l+3)\), respectively, with the first expression interpreted as zero at \(l=1\). For a harmonic function homogeneous of degree \(q\), the normal derivative adds \(q^2\) to the sphere eigenvalue in the squared gradient norm. Apply this observation to the function and then to each Cartesian derivative. In particular \(\|T(r,\cdot)\|_{L^2(S^2)}\le M/(1+r^2)\) implies \(|G_l(r)|\le C(1+l)M/(1+r^2)\) for each normalized harmonic, by the radial factors in the formula. The inner coefficient is absent at \(l=1\). A stronger spherical norm is still needed to sum the high degrees.

As a scalar test, take \(T(y)=g(r)B\) for a constant real symmetric trace-free matrix \(B\). In the unnormalized degree-two harmonic \(\mathscr H_2=\Omega\cdot B\Omega\) one has \(f_r=-g'\), \(f_g=-g'/2\). The force formula gives \(G_2=-3g+9r^{-3}\int_0^r a^2g(a)\,da\). Its degree-two negative Laplacian is \(3g''-3g'/r\), also obtained from the radial double curl of the original stress divergence.

For the steady azimuthal mean of an actual trial, the two radial integrals in the Leray projection can be evaluated as stable one-dimensional recurrences. In \(x=\log r\), write
\(s_+(x)=e^x[f_r(e^x)+(l+1)f_g(e^x)]\) and \(s_-(x)=e^x[f_r(e^x)-lf_g(e^x)]\). The inner integral with its radial prefactor is
\(\int_{-\infty}^x e^{-(l+1)(x-y)}s_+(y)\,dy\), and the outer one is
\(\int_x^\infty e^{-l(y-x)}s_-(y)\,dy\). A linear interpolant of \(s_\pm\) has an exact exponential integral on each mesh interval. For mesh width \(d\), an upper bound \(M\) on the corresponding second derivative gives a global recurred error at most \(M d^2/(8k)\) at rate \(k=l+1\) or \(l\), because the positive exponential kernel has mass \(1/k\). For a truncated endpoint the missing contribution is at most the supremum of \(|s_\pm|\) on that tail times \(e^{-k\,\mathrm{dist}(x,\mathrm{endpoint})}/k\). Differentiating the formula for \(G_l\) gives \((rG_l)'\) using the same two recurred integrals plus the local \(f_g\). Therefore the exact squared projected radial and tangential coefficient norm on degree \(l\), for unit spherical normalization, is
\[
\int_0^\infty\left(|G_l|^2+\frac{|(rG_l)'|^2}{l(l+1)}\right)\,dr.
\]
The azimuthal component of the steady mean is already orthogonal to pressure gradients. The sampled implementation reproduces the degree-two stress test with maximum errors \(0.001672,0.000415,0.000104\) on \(0.1<r<20\) at 100, 200 and 400 radial points. It uses sampled angular coefficients, so this numerical convergence check gives no validated residual bound for a nonlinear checkpoint. [Steady mean pressure probe](axisymmetric_pressure_probe.py)

### Sampling the inverse from quadratic stress

For one normalized harmonic \(Y\), use the six angular moments

\[
a=\langle T_{rr},Y\rangle,\quad b=\langle T_{rT},\nabla_S Y\rangle,\quad
c=\langle\operatorname{tr}_S T_{TT},Y\rangle,\quad d=\langle T_{TT},\nabla_S^2Y\rangle,
\quad b_X=\langle T_{rT},X\rangle,\quad d_X=\langle T_{TT},\nabla_S X\rangle,
\qquad X=e_r\times\nabla_S Y.
\]

The logarithmic convolution inputs for the radial projection of \(-\operatorname{div}T\) are

\[
s_+=(l-1)a+2(l-1)b/l+c+d/l,\qquad
s_-=-(l+2)a+2(l+2)b/(l+1)+c-d/(l+1).
\]

Writing \(I_+,I_-\) for exponential convolutions with rates \(l+1,l\), the radial source is \(l(l+1)(I_+s_++I_-s_-)/(2l+1)-b\). These are the inner and outer harmonic Hessian contractions above, expressed in the spherical frame. The inner input is identically zero at degree one. For the second scalar equation with \(Z=r(\operatorname{curl}U)_r\), the source is \((\partial_{\log r}b_X+3b_X-d_X)/r\). This follows by projecting the tangential component of \(\operatorname{div}T\), with the minus sign for the velocity force canceled by the radial curl of \(X\).

In a single dechirped frequency sector, the radial integrals retain the relative phase \(e^{i\phi(v)-i\phi(x)}\) and the toroidal derivative is \(\partial_{\log r}+i\phi'\). The sampled implementation continues the inner Hessian moment by its smooth leading power \(r^{l-2}\) and the outer moment by \(r^{-2-2i\kappa}\) from the two grid endpoints. It avoids taking a radial second derivative of the input velocity in the quadratic stress calculation. At \(150\)-by-\(36\) resolution for the one-trace trial, the stress route gives weighted corrections \((625.163,10.293,0.3080)\) for the mean, fundamental and second harmonic. A separate calculation building the Lamb vector from the velocity and its curl gives \((625.631,10.374,0.3088)\) on the same grid. The comparison is numerical. [Stress projection and sampled inverse](spherical_stress_projection.py)

### Error bounds for a log-radial Leray calculation

The physical pressure projection at angular degree \(l\ge1\) can be evaluated in \(v=\log r\) without differentiating sampled coefficients. Let \(f,g,h\) be the radial, angular-gradient, and toroidal coefficients for the normalized scalar harmonic. Set \(A_+=r(f+(l+1)g)\), \(A_-=r(f-lg)\), and \(C=rg\). Define

\[
I_+(v)=\int_{-\infty}^v e^{-(l+1)(v-s)}A_+(s)\,ds,
\qquad
I_-(v)=\int_v^\infty e^{-l(s-v)}A_-(s)\,ds.
\]

Then the projected radial product \(R=r(\mathbb P F)_r\) and the tangential product \(D=(1+\partial_v)R\) are

\[
R=\frac{l(l+1)}{2l+1}(I_++I_-),\qquad
D=\frac{l(l+1)}{2l+1}\left(-lI_++(l+1)I_-+(2l+1)C\right).
\]

The unprojected toroidal coefficient \(h\) is retained. The projected poloidal energy of the normalized scalar harmonic is \(\int e^v(|R|^2+|D|^2/(l(l+1)))\,dv\). Conjugation by \(e^{v/2}\) gives both kernels the same positive decay rate \(l+1/2\) in ordinary \(L^2(dv)\). Young's inequality therefore bounds either operator on \(L^2(e^v\,dv)\) by \((l+1/2)^{-1}\). Given input errors \(\epsilon_+,\epsilon_-,\epsilon_C\) in that norm, use

\[
\begin{aligned}
\|\delta R\|&\le \frac{l(l+1)}{(2l+1)(l+1/2)}(\epsilon_++\epsilon_-),\\
\|\delta D\|&\le \frac{l(l+1)}{2l+1}
\left(\frac{l\epsilon_++(l+1)\epsilon_-}{l+1/2}+(2l+1)\epsilon_C\right).
\end{aligned}
\]

These errors can include discarded radial tails in the same norm. For a chirped coefficient \(e^{i\Phi(v)} G(v)\), linearly interpolate \(\Phi\) and \(G\) separately on a cell of width \(h_0\). Its uniform coefficient error is at most \(h_0^2(\sup|G''|+\sup|G|\sup|\Phi''|)/8\). This bound is independent of \(\sup|\Phi'|\). For \(\Phi=-n\omega\log(1+e^{2v})\), \(|\Phi''|\le |n\omega|\). Multiply the squared cell error by \(\int_{\mathrm{cell}}e^v\,dv\) to accumulate the Hilbert-space error. The approximating convolutions are elementary inside each cell, since each phase is affine and each amplitude is linear there. Their poloidal squared norm can thus be integrated piecewise with interval bounds instead of a final trapezoid rule. The numerical probe uses the exact cell update for these interpolants and sampled norm integration. The interval input and output enclosures have yet to be implemented. [Spherical pressure probe](spherical_pressure_probe.py)

### Sampling the full free inverse in log radius

For numerical comparison one can solve the poloidal and toroidal free equations on the same spherical grid as the Leray calculation. Let \(\lambda\) be the squared trial length in dimensionless variables, \(x=\log r\), \(a=r^2/(1+r^2)\), and \(\sigma=\eta+i\kappa\). Write the unknown scalar coefficient as \(w=(1+r^2)^{-\sigma}V(x)\), removing both the phase and the homogeneous tail power. The dimensionless scalar equation for \(V\) is

\[
-V_{xx}+(\lambda r^2/2-1+4\sigma a)V_x
+\left[l(l+1)+\sigma a\left(\lambda+2+\frac4{1+r^2}\right)-4\sigma^2a^2\right]V
=r^2(1+r^2)^\sigma f .
\]

Here \(\eta=0\), \(f=G\) for the radial product, and \(\eta=1/2\), \(f=-l(l+1)f_h\) for the radial vorticity. The gauge cancels the unbounded imaginary potential and removes the far-field power from the unknown. The grid uses a regular inner relation \(V(x-h)=e^{-lh}V(x)\) and a constant outer extension for \(V\). The two off-diagonal real weights for diffusion and drift are chosen to reproduce the local homogeneous exponential for a constant real drift. The imaginary derivative uses centered differences. The resulting tridiagonal solution gives the sampled free response without refitting it to a rational velocity basis.

In the full projection-to-inverse test, the sampled weighted velocity error for a manufactured steady poloidal mode falls from about \(1.91\times10^{-3}\) to \(2.76\times10^{-5}\) from 100 to 800 radial nodes. The corresponding relative errors for a chirped order-seven mode are \(0.02894\), \(0.01386\), \(0.00638\), and \(0.00275\) at 100, 200, 400, and 800 nodes. These tests include angular projection and velocity reconstruction. The numerical output does not give an interval bound for the full inverse or its tail. [Sampled full inverse](similarity_radial_inverse.py)

For continuation, replace the linear drift and reaction by \(g y\cdot\nabla+(1-g)\) in the velocity equation. The reactions of the scalar products \(rU_r\) and \(r(\operatorname{curl}U)_r\) become \(\eta_R=1-2g\) and \(\eta_Z=1-g\), respectively. Put \(\sigma=(\eta+i\kappa)/(2g)\) for each scalar equation. The same gauge then gives drift \(\lambda g r^2-1+4\sigma a\) and potential

\[
 l(l+1)+\sigma a\left(2g\lambda+2+\frac4{1+r^2}\right)-4\sigma^2a^2.
\]

This follows by replacing \(\partial_x\) by \(\partial_x-2\sigma a\) and canceling the order-\(r^2\) potential. The physical velocity has homogeneous decay exponent \(\beta=(1-g)/g\), and the quadratic stress has phase exponent \(-\kappa/g\) and decay exponent \(2\beta\). Thus the stress projection uses chirp parameter \(\kappa/(2g)\) and the outer convolution continuation has denominator \(l+2\beta+i\kappa/g\). Manufactured radial solutions with \(g=0.47,0.502,0.56\) give maximum scalar errors \(0.01060,0.01841,0.00328\) on 160 points and \(0.00414,0.00850,0.00147\) on 320 points. This tests the changed linear operator and leaves the nonlinear continuation problem open. [Variable-dilation continuation in Appendix C.3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf) · [Sampled radial inverse](similarity_radial_inverse.py) · [Stress projection](spherical_stress_projection.py)

For a Laurent-polynomial trial, the angular input can also be computed exactly. Project the three scalar polynomials \(y\cdot F\), \(\operatorname{div}F\), and \(y\cdot\operatorname{curl}F\) onto unnormalized associated Legendre harmonics. With their radial coefficients \(R_F,D_F,Z_F\) at degree \(l\ge1\), the source coefficients are

\[
rf_r=R_F,\qquad rf_g=\frac{(rR_F)'-r^2D_F}{l(l+1)},\qquad f_h=-\frac{Z_F}{l(l+1)}.
\]

The radial derivative uses the actual common logarithmic phase. The rational implementation was checked on a steady gradient, a chirped order-seven gradient, and an axisymmetric swirl. It gives exact angular input for later radial interval evaluations. [Exact spherical force coefficients](radial_profile_pressure.py)

### The Green function for the velocity trace

For a spherical degree \(l\ge1\) consider the scalar equation

\[
-w''-\frac2r w'+\frac{l(l+1)}{r^2}w+
\lambda\left(\frac r2w'+(\eta+i\kappa)w\right)=f.
\]

The poloidal radial product uses \(\eta=0\), and the radial vorticity product uses \(\eta=1/2\). Write \(c=\lambda/4>0\), \(\sigma=\eta+i\kappa\), \(a=l/2+\sigma\), \(b=l+3/2\) and \(d=b-a\). The substitution \(w(r)=r^l v(cr^2)\) gives Kummer's homogeneous equation. Its regular and exterior solutions are \(p(r)=r^l\mathbf M(a,b,cr^2)\) and \(q(r)=r^l U(a,b,cr^2)\), using Olver's normalization of \(\mathbf M\). For \(m(r)=r^2e^{-cr^2}\), their Wronskian satisfies

\[
m(r)(pq'-p'q)=-2c^{1-b}/\Gamma(a).
\]

For \(f=O(r^l)\) near zero and \(f=O(r^{-2\eta-2})\) at infinity, the Green solution is regular at zero and has \(w=O(r^{-2\eta})\) at infinity. In Green's formula the factor multiplying \(q(r)\) tends to \((\Gamma(a)c^{b-1}/2)\int_0^\infty p(s)m(s)f(s)\,ds\). The other term is \(O(r^{-2\eta-4})\), since \(p(r)=O(e^{cr^2}r^{2\eta-3})\) at infinity and \(\int_r^\infty q(s)m(s)f(s)\,ds=O(e^{-cr^2}r^{-4\eta-1})\). Using \(r^{2\sigma}q(r)\to c^{-a}\) and the beta integral for \(\mathbf M\) gives

\[
\lim_{r\to\infty} r^{2\sigma}w(r)
=\frac{c^{d-1}}{2\Gamma(d)}\int_0^\infty s^{l+2}f(s)
\int_0^1 e^{-cs^2 z}(1-z)^{a-1}z^{d-1}\,dz\,ds.
\]

The endpoint powers are positive-integrable for the stated \(l\) and \(\eta\). At infinity the inner integral is \(O(s^{-2\operatorname{Re}d})\), so the outer integrand is \(O(s^{-3})\). The sources are [the Kummer Wronskian](https://dlmf.nist.gov/13.2.E34), [the exterior asymptotic](https://dlmf.nist.gov/13.2.E6), and [the beta representation](https://dlmf.nist.gov/13.4.E1).

When \(\kappa=0\) the kernel is positive. Its response to the pointwise majorant \(s^{-2\eta-2}\) is explicit. First integrate in \(s\), obtaining \(\Gamma(\gamma)c^{-\gamma}z^{-\gamma}/2\) with \(\gamma=(l+1-2\eta)/2\). Then \(d-\gamma=1\), so the remaining beta integral is \(1/a\). Including the prefactor, the mass is

\[
\frac{1}{4a\gamma}
=\frac{1}{l(l+1)+2\eta(1-2\eta)}=\frac{1}{l(l+1)}
\qquad(\eta\in\{0,1/2\}).
\]

In particular, a steady scalar forcing error satisfying \(|\delta f(s)|\le E s^{-2\eta-2}\) changes the trace by at most \(E/[l(l+1)]\). Piecewise positive bounds work by adding the restricted kernel masses on each interval. The estimate controls an outer trace directly and does not require bounding an artificial far-end boundary condition in the differential solve.

To bound omitted cells, normalize the kernel times \(s^{-2\eta-2}\) to a probability law. The variables \(Z=z\) and \(Y=cs^2z\) become independent, with \(Z\) of density \(a(1-z)^{a-1}\) on \((0,1)\) and \(Y\) of gamma shape \(\gamma\) and rate one. Let \(S^2=Y/(cZ)\). By conditioning on \(Y\) and using \(1-(1-z)^a\le\max(1,a)z\),

\[
\Pr(S\ge R)\le \min\{1,\max(1,a)\gamma/(cR^2)\}.
\]

By conditioning on \(Z\) and dropping \(e^{-y}\) in the small-\(Y\) integral,

\[
\Pr(S\le\rho)\le
\min\{1,(c\rho^2)^\gamma\Gamma(a+1)/\Gamma(a+\gamma+1)\}.
\]

Multiply these probabilities by \(E/[l(l+1)]\) to bound the trace errors on the omitted tails.

For sampled quadrature use \(z=\sin^2\theta\), so both endpoint exponents in the transformed integrand are nonnegative integers for the steady harmonics. The implementation evaluates the logarithmic radial integral and truncates the inner quadrature at a large value of \(cr^2z\). For \(\lambda=4\), it reproduces the unit trace of the manufactured modes \(r/(1+r^2)\) in degree one with \(\eta=1/2\), and \(r^2/(1+r^2)\) in degree two with \(\eta=0\), within \(10^{-10}\) on the 200- and 400-interval log meshes tested. Application to a nonlinear trial still requires bounds on its spherical Leray coefficients and radial quadrature before yielding an interval. [Sampled Green trace](similarity_radial_inverse.py)

#### A pressure-free angular momentum trace

For the degree-one mean toroidal component take \(Y(\Omega)=b\cdot\Omega\), normalized in \(L^2(\mathbb S^2)\). Its toroidal basis vector is \(\Omega\times\nabla_S Y=-b\times\Omega\), of squared norm \(J=2\). Let \(U\) be a smooth solenoidal trial in the dimensionless profile coordinates, with bounded \(r|U|\) and suitable decay of derivatives for the stress integral. Let \(H_\infty\) be the degree-one toroidal coefficient of the trace of the free response to \(-A\mathbb P\operatorname{div}\overline{U\otimes U}\), where the overbar denotes period average. The toroidal scalar equation has \(\eta=1/2\), \(a=1\) and \(d=3/2\). Its Green coefficient therefore pairs the stress divergence against \(W(r)(b\times y)\), where

\[
W(r)=\int_0^1 z^{1/2}e^{-cr^2z}\,dz.
\]

The pressure gradient pairs to zero because this vector test is solenoidal. In integration by parts, the derivative of \(b\times y\) pairs to zero with the symmetric stress. The remaining radial derivative gives

\[
H_\infty
=\frac{A\sqrt c}{J\sqrt\pi}\int_0^\infty -rW'(r)\,G(r)\,dr,\qquad
G(r)=r^2\int_{\mathbb S^2}\overline{(U\cdot\Omega)(U\cdot(b\times\Omega))}\,d\Omega .
\]

The boundary term at radius \(R\) is \(O(R^{-2})\) by the velocity envelope and \(W(R)=O(R^{-3})\). The normalization can also use azimuthal average measure with \(Y\) normalized in that measure.

The measure \(-rW'(r)\,dr\) has total mass \(\sqrt\pi/(2\sqrt c)\). With \(Z\) uniform on \((0,1)\), \(Y_0\) independent and gamma distributed with shape \(3/2\) and rate one, and \(S^2=Y_0/(cZ)\), the trace becomes

\[
H_\infty=\frac{A}{2J}\mathbb E[G(S)].
\]

Indeed substituting \(Y_0=cr^2z\) into \(2cr^2 z^{3/2}e^{-cr^2z}\,dr\,dz\) gives the gamma density times the constant mass. The outer and inner truncation probabilities are bounded by \(3/(2cR^2)\) and \((c\rho^2)^{3/2}/\Gamma(7/2)\) respectively. For an exact profile, its own steady toroidal trace coefficient must equal this stress average. This gives a signed scalar equation that uses only the radial transport of angular momentum and can be evaluated from the input velocity without pressure or derivatives.

#### A pressure-free poloidal trace

For a steady poloidal mode of degree \(l\), let \(K_l(r)\,dr\) denote its scalar Green trace measure with \(\eta=0\). Put \(J=l(l+1)\) and \(b_l=J/(2l+1)\), and define

\[
J_+(r)=\int_r^\infty (r/s)^{l+1}K_l(s)\,ds,\qquad
J_-(r)=\int_0^r(s/r)^l K_l(s)\,ds.
\]

Interchanging the Green trace integral with the two radial pressure integrals gives

\[
\lim_{r\to\infty}r(\mathcal L^{-1}\mathbb P F)_r\big|_Y
=\int_{\mathbb R^3} F\cdot B\,dy,\quad
B=P(r)Y\Omega+Q(r)\nabla_S Y,
\]

where \(Y\) is the corresponding unit spherical harmonic and

\[
P=\frac{b_l}{r^2}(J_++J_-),\qquad
Q=\frac{b_l}{J r^2}\bigl((l+1)J_+-lJ_-\bigr).
\]

In fact \((r^2P)'=r J Q\), since the boundary \(K_l\) contributions cancel, so \(B\) is solenoidal. At zero its leading term is a constant multiple of \(\nabla(r^l Y)\), and at infinity \(B=O(r^{-2})\), \(\nabla B=O(r^{-3})\). For a smooth velocity with \(U=O(r^{-1})\) and \(\nabla U=O(r^{-2})\), the trace of the free response to \(-A\mathbb P\operatorname{div}\overline{U\otimes U}\) is therefore

\[
A\int_{\mathbb R^3}\overline{U\otimes U}:\nabla B\,dy .
\]

No derivatives of \(U\) enter this last integral. With \(u=U\cdot\Omega\) and \(V=U-u\Omega\), its integrand before averaging is

\[
P' u^2Y+
\left(Q'+\frac{P-Q}{r}\right)u\,\nabla_S Y\cdot V+
\frac P r Y|V|^2+\frac Q r\,\operatorname{Hess}_S Y(V,V).
\]

In degree two, put \(x=cr^2\) and write \(\mathsf P_\alpha(x)=\Gamma(\alpha)^{-1}\int_0^x e^{-t}t^{\alpha-1}\,dt\). Here \(a=1\), \(d=5/2\), so \(rK_2(r)=\mathsf P_{5/2}(x)/(2c)\). Integration by parts gives

\[
J_+(r)=\frac{1}{6c}\left(\mathsf P_{5/2}(x)+
\frac{x^{3/2}e^{-x}}{\Gamma(5/2)}\right),\qquad
J_-(r)=\frac{1}{4c}\left(\mathsf P_{5/2}(x)-\frac{5}{2x}\mathsf P_{7/2}(x)\right).
\]

These closed kernels apply to the dominant steady poloidal degree in the order-seven trial. The stress integral gives a second calculation of its trace, with no pressure projection or outer boundary in the numerical evaluation.

For interval computation, use the unnormalized \(Y=P_2(\cos\theta)\), then multiply its pairing by \(\sqrt{5/2}\) for unit norm in azimuthal average measure. Multiplying each of the four angular moments in the strain formula by \(r^2\) gives an ordinary polynomial \(M_j\) in \(u=(1+r^2)^{-1/2}\) for the current rational trial. The angular integrals are exact rational beta moments, since the logarithmic phases cancel in each matched mode pair. Each \(M_j(1)=0\) by regularity at the origin. Divide by \(1-u\) exactly and bound the quotient on each dyadic cell by subdividing its Bernstein coefficients.

Write \(k=rK_2(r)\), and let \(C_j(r)\) be the four coefficients of the angular moments after multiplying \(P',Q'+(P-Q)/r,P/r,Q/r\) by \(r^3\). Changing variables in the trace integral gives

\[
\sum_j\int_0^1 C_j(r(u))\frac{u}{(1-u)(1+u)^2}
\frac{M_j(u)}{1-u}\,du
\]

times the amplitude. The log kernel \(k(r)\) increases with \(r\), and the definitions by integration on \((s/r)\) show that \(J_\pm(r)\) also increase. Bound all three using endpoint incomplete-gamma intervals. On the last cell containing \(u=1\), bound \(C_j/(1-u)\) using \(cr^2\le 2c(1-u)/u_{\min}^2\) before taking the endpoint limit. The radial weight there is \(u/(1+u)^2\le1/4\). Incomplete gamma values near zero use alternating Taylor bounds; large arguments use explicit gamma tail bounds. This gives an interval over the whole radial domain.

On the manufactured mixed poloidal and swirl field, the sampled degree-two trace defect is approximately \(-0.09504422\), and eight levels of dyadic subdivision enclose it in \([-0.097652,-0.092437]\). The degree-one toroidal identity agrees with the independent Green input-to-output calculation within \(2\times10^{-10}\) on the manufactured grids. For a trial, the degree-two trace interval also lower-bounds the full physical weighted correction via \(\int_{-1}^1 |\sqrt{5/2}P_2(\mu)|\,d\mu=4\sqrt{5/2}/(3\sqrt3)\) and the physical velocity normalization. [Exact angular moments and interval trace](steady_stress_trace_certificate.py)

For the existing order-seven localized-enstrophy trial at \(\omega=6\), \(\lambda=35.619905\), and \(A=323.273286\), nine subdivisions by bisection enclose the radial degree-two defect in \([-0.785664,-0.689198]\). This gives a strict physical weighted correction lower bound of \(183.04\) from that component alone. For the subsequent weighted fit preserving the trace, the interval at \(\lambda=34.126683814993875\) is \([-0.76153425,-0.66044946]\) and the corresponding lower bound exceeds \(175.41\). Both estimates use exact angular coefficients and interval integration over the full radial range. [Baseline checkpoint](rotation-order7-rigid-local-enstrophy-fit.json) · [Weighted fit checkpoint](rotation-order7-rigid-weighted-inverse-fit.json)

The interval computation also works for any even degree \(l\ge2\). Put \(a=l/2\), \(d=(l+3)/2\), \(p=(l+1)/2\), \(x=cr^2\), and

\[
E_j=(-1)^j {a-1\choose j}\frac{\gamma(d+j,x)}{x^j},\qquad
\gamma(d,x)=\int_0^x e^{-t}t^{d-1}\,dt.
\]

The log kernel is \(k=\sum_j E_j/(2c\Gamma(d))\). Integration by parts in its two exterior averages gives

\[
\begin{aligned}
J_+&=\frac1{4c\Gamma(d)}\sum_{j=0}^{a-1}
\frac{(-1)^j{a-1\choose j}}{p+j}
\left(\frac{\gamma(d+j,x)}{x^j}+x^p e^{-x}\right),\\
J_-&=\frac1{4c\Gamma(d)}\sum_{j=0}^{a-1}
\frac{(-1)^j{a-1\choose j}}{a-j}
\left(\frac{\gamma(d+j,x)}{x^j}-\frac{\gamma(d+a,x)}{x^a}\right).
\end{aligned}
\]

The integral representation of \(2c\Gamma(d)k\) is \(\int_0^x e^{-t}t^{d-1}(1-t/x)^{a-1}\,dt\), which is increasing in \(x\) for \(a\ge1\). The same endpoint interval method therefore applies. The angular Hessian in azimuthal average coordinates uses \((1-\mu^2)P_l''-\mu P_l'\) in the polar direction and \(-\mu P_l'\) in the azimuthal direction, giving exact beta integrals. For \(l>2\), the uniform trace functional bound \(\int|\sqrt{(2l+1)/2}\,P_l|\,d\mu\le\sqrt2\) converts a verified scalar magnitude to a physical weighted lower bound. The extension was checked on manufactured degrees two, four, and six. [Interval calculation for even degrees](steady_stress_trace_certificate.py)

For the degree-two tail fit evaluated at squared length \(29.4061483939\), the degree-four radial trace defect lies in \([-0.67761351,-0.60860563]\). Its physical weighted velocity correction is therefore at least \(139.120389\) at that tested length. This numerical length lies in the separately certified enstrophy bracket \([29.40614,29.40615]\). [Degree-two tail fit](rotation-order7-rigid-poloidal-trace-fit.json)

An optional midpoint enclosure takes into account cancellation within each interior cell. For a Bernstein polynomial \(b\) on a cell of width \(h\) and midpoint \(v\), compute \(\int b\) and \(\int (u-v)b(u)\,du\) from its exact Bernstein coefficients. With weight \(w\), use an interval for \(w(v)\) and a uniform interval \([d_-,d_+]\) for \(w'\) on the cell. Replacing the slope by its midpoint has integral error at most \((d_+-d_-)\|b\|_\infty h^2/8\). Intersect this interval with the basic Bernstein enclosure and use the basic estimate on the two end cells. At depth eight this gives degree-four defect \([-0.00570375,0.00485840]\) in the six-trace checkpoint at squared length \(29.4061483939\) and amplitude \(474.03757947009893\). The interval includes zero. [Six-trace checkpoint](rotation-order7-rigid-six-trace-fit.json) · [Midpoint variant](steady_stress_trace_certificate.py)

#### The sign of the swirl contribution

For \(Y=P_2(\mu)\), the coefficient of \(\overline{|U_\phi|^2}\) in the logarithmic radial stress integral is

\[
\frac35\bigl[-J_+-J_-+5\mu^2J_-\bigr].
\]

This follows from the \(P/r\) and \(Q/r\) terms in the strain expression, since \(\operatorname{Hess}_S P_2(e_\phi,e_\phi)=-3\mu^2\). On the equatorial band \(|\mu|\le1/\sqrt5\), the coefficient is at most \(-3J_+/5\) at every radius. It is also negative at every angle when \(x=cr^2\le3/4\). Indeed

\[
J_-\le\frac{x^{5/2}}{35c\Gamma(5/2)},\qquad
J_+\ge\frac{e^{-x}x^{3/2}}{6c\Gamma(5/2)}
\left(1+\frac{2x}{5}\right).
\]

For the upper bound write its numerator as \(\int_0^x(1-t/x)e^{-t}t^{3/2}\,dt\) and drop the exponential. For the lower bound use \(e^{-t}\ge e^{-x}\) in the lower incomplete gamma integral. The ratio of the displayed bounds decreases in \(x\), and is above \(9/2\) at \(x=3/4\) by \(e^{-3/4}\ge59/128\). The coefficient is therefore at most \(-J_+/15\) in this core, which extends to physical radius \(\sqrt3\). This is a sign constraint on one quadratic contribution. The poloidal and mixed stress terms still enter the full trace equation.

#### Correcting one prescribed trace at large radius

For the degree-two radial trace, denote the linear trace functional by \(L(U)\) and the quadratic adjoint stress response by \(H(U)\). Let \(V_R\) be a steady solenoidal field supported in \(r\ge R\), equal beyond \(2R\) to the homogeneous poloidal mode with \(L(V_R)=1\). It can be built by cutting off the radial product before recovering its tangential coefficient from divergence. Scaling from \(R=1\) gives \(\sup r|V_R|\) independent of \(R\), with \(\|\nabla V_R\|_2=O(R^{-1/2})\). For \(U\) with bounded \(r|U|\), the identity \(H(U+\gamma V_R)=L(U+\gamma V_R)\) becomes

\[
\gamma=H(U)-L(U)+H(U+\gamma V_R)-H(U).
\]

Since \(\nabla B=O(r^{-3})\), the last difference has size \(O(R^{-2})(|\gamma|+\gamma^2)\), and Lipschitz constant \(O(R^{-2})\) on any bounded \(\gamma\) interval. Thus at fixed \(\lambda\), for large enough \(R\) the equation has an exact solution with \(\gamma=H(U)-L(U)+O(R^{-2})\). The same construction works for finitely many selected mean trace outputs with corresponding independent exterior lifts. It establishes compatibility of selected traces while preserving the core velocity. The weighted defect can still be large in the transition region, and changing the leading trace can increase the differential residual there because of the similarity drift.

### Exact angular coupling for general radial profiles

At spherical degree \(l\ge1\), let \(R\) be the coefficient of \(rU\cdot\Omega\) and \(Z\) that of \(r\operatorname{curl}U\cdot\Omega\). With \(J=l(l+1)\), the coefficients in the radial, gradient and toroidal bases are

\[
U\ \longleftrightarrow\
\left(\frac Rr,\frac{R+rR'}{Jr},-\frac ZJ\right),
\qquad
\operatorname{curl}U\ \longleftrightarrow\
\left(\frac Zr,\frac{Z+rZ'}{Jr},
\frac{R''+2R'/r-JR/r^2}{J}\right).
\]

This allows radial functions given by splines or by a differential solve. For the nonlinearity \((\operatorname{curl}U)\times U\), take spherical harmonics \(Y_p,Y_q,Y_l\) with Laplace eigenvalue magnitudes \(J_p,J_q,J_l\), and define \(G_{pql}\) and \(B_{pql}\) as the scalar output coefficients of \(Y_p Y_q\) and \(\{Y_p,Y_q\}=\Omega\cdot(\nabla_S Y_p\times\nabla_S Y_q)\). The coefficient of \(\nabla_S Y_p\cdot\nabla_S Y_q\) is \((J_p+J_q-J_l)G_{pql}/2\) by the Laplacian product rule. For the tangential field \(Y_p\nabla_S Y_q\), the gradient and toroidal output coefficients are

\[
\frac{J_q+J_l-J_p}{2J_l}G_{pql},\qquad
-\frac{B_{pql}}{J_l}.
\]

The toroidal identity uses cyclic integration by parts for the Poisson bracket on the sphere. Applying \(\Omega\times\) swaps the gradient and toroidal directions, with a minus sign on the new gradient coefficient. These identities give all angular couplings of the cross product, using just \(G_{pql}\), \(B_{pql}\), and the eigenvalue magnitudes.

In the unnormalized associated Legendre convention, both couplings are exact rational integrals after dividing \(B_{pql}\) by \(i\). Write \(Y_p=F_p(\mu)e^{im_p\phi}\) and \(F_p=(1-\mu^2)^{|m_p|/2}P_p(\mu)\) with monic \(P_p\). The convolution condition is \(m_l=m_p+m_q\). The scalar products reduce to polynomial moments of \((1-\mu^2)^{(|m_p|+|m_q|+|m_l|)/2}\). The bracket is \(i(m_p F_p F_q'-m_q F_p'F_q)e^{im_l\phi}\). Factoring out the differentiated radial weight leaves a polynomial moment with one lower power of \(1-\mu^2\). If that power would be negative, all three orders vanish and the bracket is zero. The implementation agrees with independent angular quadrature on mixed and opposite azimuthal modes to below \(2\times10^{-13}\) on the tested couplings. [Exact coefficients](spherical_nonlinear.py)

### Turning scalar residual enclosures into velocity enclosures

For a poloidal mode of degree \(l\ge1\), let \(J=l(l+1)\) and use \(\phi(r)=r/(1+r^2)^{1/2}\) as a supersolution for \(R\). For any squared length \(\lambda>0\), the real scalar operator in that sector obeys

\[
\left[-\partial_r^2-\frac2r\partial_r+\frac{J}{r^2}+\frac{\lambda r}{2}\partial_r\right]\phi
\ge \frac{Jr}{(1+r^2)^{3/2}} .
\]

The diffusion term is \(3r/(1+r^2)^{5/2}+[J(1+r^2)-2]/[r(1+r^2)^{3/2}]\), and the drift is nonnegative. The imaginary similarity term drops out of the comparison. If a smooth regular approximation has scalar residual \(e\) with \(|e(r)|\le\epsilon r/(1+r^2)^{3/2}\), the bounded error \(u=R-\widetilde R\) therefore satisfies \(|u|\le(\epsilon/J)\phi\). This gives the reciprocal-distance bound for its radial velocity \(u/r\).

To recover the tangential velocity error, let \(m(r)=r^2e^{-\lambda r^2/4}\) and \(B(r)=J/r^2+i\lambda\kappa\). The error satisfies \((m u')'=m(Bu-e)\). Integrate from zero when \(r\le r_*:=\min(1,\lambda^{-1/2})\) and from infinity otherwise. The endpoint terms vanish for a regular bounded radial solution with the corresponding far-field derivative bound. At the inner end the above value bound gives

\[
|u'(r)|\le e^{1/4}\epsilon\left(\tfrac12+\tfrac14(1+\lambda|\kappa|/J)r^2\right).
\]

At the outer end, \(m(r+t)/m(r)\le(1+t/r)^2e^{-\lambda r t/2}\) for \(t\ge0\), which gives

\[
|u'(r)|\le \frac{2\epsilon}{\lambda r}\left(1+\frac4{\lambda r^2}+\frac8{\lambda^2r^4}\right)
\left(\frac2{r^2}+\frac{\lambda|\kappa|}{J}\right).
\]

Together these bound the pointwise envelope of \((r u)'/(rJ)\) by a finite explicit multiple of the enclosed scalar residual. In the toroidal equation use \(\psi=(1+r^2)^{-1/2}\). Its real operator image is at least \(J(1+r^2)^{-3/2}\) for every \(\lambda>0\), since \(-\Delta\psi=3(1+r^2)^{-5/2}\) and \(\lambda(\psi+r\psi')/2=\lambda(1+r^2)^{-3/2}/2\). The toroidal velocity uses the scalar value divided by \(J\) and needs no derivative enclosure. These estimates permit independent validation of an interpolated radial inverse once a uniform residual in each scalar equation and the angular tails are enclosed.

### A separated integral for the radial free operator

For actual interval evaluation of these scalar resolvents, write \(b=e^{-t/2}r\), \(\tau=1-e^{-t}\), and \(z=ba/(2\tau)\). The heat formula and the spherical harmonic integration formula give the inverse on a source coefficient \(S_l\),

\[
\big(L_{\eta,l,\kappa}^{-1}S_l\big)(r)
=\int_0^\infty e^{-(\eta+i\kappa)t}
\frac{4\pi}{(4\pi\tau)^{3/2}}\int_0^\infty
e^{-(b^2+a^2)/(4\tau)}\,i_l(z)\,S_l(a)\,a^2\,da\,dt .
\]

Here \(i_l(z)=\tfrac12\int_{-1}^1 e^{zv}P_l(v)\,dv\), with \(P_l\) the Legendre polynomial. Rodrigues' formula and integration by parts give the positive representation

\[
e^{-z}i_l(z)=\frac{1}{2z\,l!}\int_0^{2z}
e^{-q}q^l\left(1-\frac{q}{2z}\right)^l\,dq
\le \frac{1}{2z}\left(1+\frac{l}{2z}\right)^{-l-1}.
\]

The last bound follows by replacing the power by \(\exp(-lq/(2z))\) and extending the integral. Equivalently the Gaussian factor times \(i_l\) is \(e^{-(b-a)^2/(4\tau)}\) times this positive expression. For small \(z\), Rodrigues' formula gives \(e^{-z}i_l(z)\le z^l/(2l+1)!!\). These bounds avoid cancellation of alternating spherical polynomial terms when estimating the time integral. The part \(0<t<\epsilon\) for a bounded scalar source is bounded by \(\epsilon\|S_l\|_\infty\) for \(\eta\ge0\), because \(0\le i_l(z)\le i_0(z)\) and the degree-zero heat kernel has radial mass one. For \(t\) large at fixed \(r\), the small-\(z\) bound gives a bound of order \(e^{-(\eta+l/2)t}\) after radial integration against the Gaussian, with a constant depending on \(r,l\). In particular the representation converges even for \(\eta=0,l\ge1\). [NIST integral representations](https://dlmf.nist.gov/10.54) · [NIST Rodrigues formulas](https://dlmf.nist.gov/18.5)

For the toroidal component write \(K_l\) for the radial kernel, including its exponential and \(i_l\) factor outside the source and radial volume. Let \(\mathscr T_l=\Omega\times\nabla_{S^2}\mathscr H_l\) and define

\[
\tau_l(a)=\frac1{l(l+1)}\int_{S^2}(T(a\Omega)\Omega)\cdot\overline{\mathscr T_l}\,d\Omega,
\quad
\sigma_l(a)=\frac1{l(l+1)}\int_{S^2}T(a\Omega):\nabla_{S^2}^{\mathrm{amb}}\overline{\mathscr T_l}\,d\Omega .
\]

The angular derivative here is the Euclidean vector derivative along sphere directions. Testing \(F=-\operatorname{div}T\) against \(g(a)\mathscr T_l\) gives \(a^2 f_h=-\partial_a(a^2\tau_l)+a\sigma_l\) in the radial variable. Since the torque mode satisfies \(L_{1/2,l,\kappa}h_l=f_h\), integrate by parts in \(a\) to write it using undifferentiated stress:

\[
h_l(r)=\int_0^\infty e^{-(1/2+i\kappa)t}\int_0^\infty
\big[\partial_a K_l(r,a,t)\,a^2\tau_l(a)+K_l(r,a,t)\,a\sigma_l(a)\big]\,da\,dt .
\]

The two angular tests in \(\tau_l,\sigma_l\) use only degrees \(l-1,l+1\) of Cartesian stress. The entries of \(\mathscr T_l\) are rotation generators applied to the degree \(l\) harmonic, so multiplication by \(\Omega_i\) and tangential differentiation make exactly the adjacent degrees as above. The time cutoff at \(t=\epsilon\) costs at most \(C\sqrt{\epsilon}(\|\tau_l\|_\infty+\|\sigma_l\|_\infty)\). For the differentiated kernel use the Legendre integral with \(|P_l|\le1\), then bound by the \(L^1(\mathbb R^3)\) norm of the Gaussian gradient. For the term with \(a\sigma_l\), the degree-zero heat kernel bounds the Gaussian convolution with \(|y|^{-1}\), which is at most \(C/\sqrt{\tau}\) uniformly in the output point. At large time the same Rodrigues representation, differentiated once, gives \(i_l'(z)\le C_l(z^{l-1}+z^l)e^z\), so the time integral of the differentiated radial kernel retains the factor \(e^{-lt/2}\) at each fixed \(r\). This provides a separated expression for both poloidal and toroidal parts of the free response from stress with no derivatives of the input.

For the poloidal scalar \(R_l\) one can differentiate the separated formula once in the output radius, with a factor \(e^{-t/2}\partial_b K_l\). The short-time error is of order \(\sqrt\epsilon\|G_l\|_\infty\) by the same heat gradient estimate. On a bounded interval of output radii containing zero, \(R_l(r)/r=\int_0^1 R_l'(\theta r)\,d\theta\) avoids dividing a pointwise interval by a small number.

### Gaussian control of radial truncation

The real part of \(L_{\eta,l,\kappa}\) is self-adjoint with radial measure \(r^2e^{-r^2/4}\,dr\). Substituting \(f_l(r)=r^l h(r^2/4)\) reduces it to
\[
\eta+\frac l2-x\,\partial_x^2+(x-l-\tfrac32)\partial_x
\]
with measure a constant multiple of \(x^{l+1/2}e^{-x}dx\). The normalized Laguerre polynomials of parameter \(l+\tfrac12\) have eigenvalues \(j\ge0\) under the differential part, and the phase term adds \(i\kappa\). Thus the omitted components \(j\ge J\) of the radial inverse are bounded in Gaussian \(L^2\) by
\[
\left[(\eta+l/2+J)^2+\kappa^2\right]^{-1/2}
\]
times the Gaussian \(L^2\) size of the omitted scalar source. This gives a Hilbert-space truncation bound for the radial equations with no pressure projection in the Gaussian norm. The pointwise exterior envelope still uses the comparison estimates, because the measure here strongly discounts large radii. [Laguerre differential equation and orthogonality](https://dlmf.nist.gov/18.8)

The angular energy estimate solves the discarded angular equations near a chosen trial. The linearization on the retained radial and temporal variables can be validated using a different representation of the free similarity inverse. The bounds below control the full-space operator norm from a finite matrix and explicit errors. They are conditional tests for certifying an unforced periodic profile. [High angular estimate](ShootingProfileCertificate.md#solving-the-discarded-angular-equations-with-an-energy-estimate)

## A scalar inverse in logarithmic Fourier radius

Use the unitary spatial Fourier transform and a period \(S=2\pi/\omega\) in similarity time. Work at viscosity one with \(L_0=\Delta-y\cdot\nabla/2-1/2\), \(H=\dot H^1_\sigma\), \(X=L^2_tH\), and \(Y=L^2_tL^2_y\). The time measure is divided by the period. For one time harmonic of frequency \(\gamma\), put \(q=\log|\xi|\), \(\Omega=\xi/|\xi|\), and

\[
w(q,\Omega)=e^{5q/2}\widehat u(e^q\Omega),\qquad
h(q,\Omega)=e^{3q/2}\mathbb P(\Omega)\widehat f(e^q\Omega).
\]

Then \(\|w\|_{L^2_{q,\Omega}}=\|u\|_H\), \(\|e^q w\|_2=\|\Delta u\|_2\), and \(\|h\|_2\le\|f\|_2\). Since Fourier transformation sends \(y\cdot\nabla\) to \(-3-\xi\cdot\nabla_\xi\), the equation \((i\gamma-L_0)u=\mathbb P f\) becomes

\[
-\tfrac12 w'+(\tfrac14+i\gamma+e^{2q})w=e^q h .
\]

Its unique \(L^2\) solution is

\[
w(q,\Omega)=2\int_q^\infty
e^{q/2+e^{2q}+2i\gamma q}\,e^{u/2-e^{2u}-2i\gamma u}\,h(u,\Omega)\,du .
\tag{1}
\]

This follows from the integrating factor for compactly supported smooth sources. Taking the real part of the inner product with \(w\) gives \(\|w\|_2^2/4+\|e^q w\|_2^2\le\|h\|_2\|e^q w\|_2\), so both \(\|w\|_2\) and \(\|e^q w\|_2\) are at most \(\|h\|_2\). The energy estimate extends (1) to all \(L^2\) sources by density. The homogeneous integrating-factor solution grows at \(+\infty\), so it vanishes in \(L^2\). This gives \(\|R_\omega\|_{Y\to X}\le1\), where \(R_\omega=(\partial_t-L_0)^{-1}\mathbb P\) is the periodic inverse.

The bound of one is sharp in every temporal harmonic. For a smooth unit solenoidal angular field \(g(\Omega)\), use \(h(q,\Omega)=e^{(3/2+2i\gamma)q-e^{2q}}g(\Omega)\). Formula (1) gives \(w(q,\Omega)=\frac12e^{(1/2+2i\gamma)q-e^{2q}}g(\Omega)\), since the remaining integral is elementary. The squared norms are \(\int_0^\infty r^2e^{-2r^2}\,dr\) and \(\tfrac14\int_0^\infty e^{-2r^2}\,dr\), which are equal by integration by parts. The source has finite first spatial moment, with a bound depending on \(\gamma\), so this example is consistent with the moment-dependent temporal estimate. The sampled inverse reproduces this and a phase-mismatched manufactured solution. [Reproduce the sampled inverse](radial_inverse_probe.py)

## Finite radial and spherical approximation

Choose output radii \(0<\kappa_-<\kappa_+\), input radius \(\kappa_i\ge\kappa_+\), maximum logarithmic cell length \(d\), and maximum spherical degree \(J\). Write \(F_0=\|f\|_2\) and \(F_1=\||y|f\|_2\). For a single temporal coefficient the following bounds hold uniformly in \(\gamma\).

1. The output below radius \(\kappa_-\) has gradient norm at most \(2e^{\kappa_-^2}\sqrt{\kappa_-}F_0\). For (1), square the kernel, drop the restriction \(u\ge q\), and integrate \(q<\log\kappa_-\). The inner integral is \(\int_0^\infty e^{-2r^2}\,dr<1\) and the outer integral is bounded by \(4e^{2\kappa_-^2}\kappa_-\). This bounds the Hilbert–Schmidt norm in the radial variable and hence the operator norm for each angular input.
2. The output above radius \(\kappa_+\) has gradient norm at most \(F_0/\kappa_+\), by the bound on \(e^q w\). The contribution of input above radius \(\kappa_i\) to the kept output has gradient norm at most \(e^{\kappa_+^2-\kappa_i^2}\sqrt{\kappa_+/\kappa_i}F_0\). This uses the same squared-kernel estimate and \(\int_{\kappa_i}^\infty e^{-2r^2}dr\le e^{-2\kappa_i^2}/(4\kappa_i)\).
3. On the kept output interval, approximate \(e^{-2i\gamma q}w\) by its mean in each log-radius cell, and then restore the phase factor. The radial equation gives \(\|(e^{-2i\gamma q}w)'\|_2\le (1/2+2\kappa_+^2+2\kappa_+)F_0\) on that interval. The error in gradient norm is at most \(d(1/2+2\kappa_+^2+2\kappa_+)F_0\) by the interval Poincaré inequality. The basis for a time harmonic uses the radial factor \(e^{2i\gamma q}\), so the bound uses the same mesh for every retained harmonic.
4. For the input below \(\kappa_i\), bound the angular derivative of \(h\) by \(2F_0+\kappa_i F_1\). Indeed, differentiation of \(\mathbb P(\Omega)=I-\Omega\otimes\Omega\) in the two orthonormal tangent directions has combined operator bound at most two. Angular differentiation of \(\widehat f\) contributes at most \(\kappa_i\|\nabla_\xi\widehat f\|_2\), which equals \(\kappa_i F_1\). Equation (1) acts identically on the Cartesian components and commutes with their scalar spherical harmonics. The angular output above degree \(J\) is thus bounded in \(H\) by \((2F_0+\kappa_i F_1)/\sqrt{(J+1)(J+2)}\).

For the finite approximation, restrict the input radius, retain the output interval, and perform the radial and spherical projections componentwise. Apply the Leray projection to its output. It is a contraction and fixes the exact output, so the error bounds remain valid. The same holds for any imposed orthogonal rotation or phase-symmetry projection when the input and center respect the symmetry. The total error is bounded by the sum of the four bounds. Taking \(\kappa_-\) small and \(\kappa_+\) large, followed by sufficiently large \(\kappa_i,J\) and fine cells, makes the bound arbitrarily small.

## Verifying a finite matrix with the phase condition

Let \(a\) be a smooth trial with degree \(-1\) velocity decay and degree \(-2\) gradient decay. Define the unprojected linearized convection \(C_a w=(a\cdot\nabla)w+(w\cdot\nabla)a\). There are finite uniform bounds

\[
\|C_a w\|_Y\le M\|w\|_X,\qquad
\||y|C_a w\|_Y\le M_1\|w\|_X .
\]

For example one may take \(M=\sup_t(\|a\|_\infty+2\||y|\nabla a\|_\infty)\) and \(M_1=\sup_t(\||y|a\|_\infty+2\||y|^2\nabla a\|_\infty)\), by Hardy's inequality. Use the preceding radial and spherical bounds on the retained temporal harmonics and the high-frequency estimate (15) on the others. Parseval in phase gives an operator-norm bound \(\varepsilon\) for the difference between \(T_\omega=R_\omega C_a\) and a finite-rank approximation \(Q\). The first moment is estimated on the unprojected convection, since Leray is already inside \(R_\omega\). [Temporal estimate](ShootingProfileCertificate.md#a-temporal-truncation-bound-for-the-localized-linearization)

Choose a real bounded phase functional \(\ell\) on \(X\), and a smooth solenoidal source \(e\in Y\) for the scalar equation. Put \(v_\omega=R_\omega e\), and use the max norm on \(X\times\mathbb R\). The linear map to be inverted is

\[
\mathcal A_\omega(w,\lambda)=((I+T_\omega)w-v_\omega\lambda,\ell(w)).
\tag{2}
\]

Let \(E\) be the finite-dimensional span of the range of \(Q\) and \(v_\omega\). With \(T_\omega\) replaced by \(Q\), the \(E^\perp\) component in (2) is the identity. Given \((f,\eta)\), first set \(w_\perp=P_{E^\perp}f\), then solve the matrix on \(E\times\mathbb R\) with right side \((P_E f-Qw_\perp,\eta-\ell(w_\perp))\). If \(B_E\) bounds the inverse matrix in the max norm built from \(H\)'s time-averaged norm on \(E\) and absolute value on the scalar, the replacement inverse has bound

\[
B_Q=1+B_E\max(1+\|Q\|,1+\|\ell\|).
\]

Thus a certified bound \(B_Q\varepsilon<1\) gives \(B=B_Q/(1-B_Q\varepsilon)\) for the full inverse in (2). The matrix only needs the restriction of \(Q\) to \(E\). Its full norm can use \(\|Q\|\le M+\varepsilon\).

For matrix entries, one can cut the center to \(a_R=\chi(y/R)a\), with \(\chi\) equal to one on the unit ball and zero outside the ball of radius two. The operator-norm change in \(T_\omega\) is at most \(\sup_t(\|a-a_R\|_\infty+2\||y|\nabla(a-a_R)\|_\infty)=O(R^{-1})\). This bound includes derivatives of the cutoff. After the cutoff, the unprojected linearized products on each matrix column have compact physical support. The Fourier-cell basis and its spatial derivatives are integrals on bounded spectral shells. Their inner products with the compact-source Fourier transform and (1) involve only bounded integrals after the input cutoff. Splitting the radial cells along \(u=q\) isolates the two smooth kernel pieces for interval quadrature. The compact-source cutoff error and the radial, angular and temporal omission bounds all enter \(\varepsilon\).

### Fourier coefficients of the rational trial and its residual

The rational velocity ansatz also has an explicit Fourier transform on each spectral shell. Decompose its Cartesian polynomial factors into sums of \(|x|^{2v}H_l(x)\), with \(H_l\) a homogeneous harmonic polynomial of degree \(l\). This is an exact finite angular decomposition, including the usual change from cylindrical to Cartesian vector components. Use

\[
|x|^{2v}(1+|x|^2)^{-z}
=\sum_{j=0}^{v}(-1)^j\binom vj(1+|x|^2)^{-z+v-j},\qquad z=b+in\omega.
\]

The decay assumptions on each monomial give \(\operatorname{Re}(z-v+j)>0\). For a resulting exponent \(c\) and \(r=|\xi|>0\), the unitary transform is

\[
\widehat{H_l(x)(1+|x|^2)^{-c}}(\xi)
=\frac{(-i)^l2^{1-c}}{\Gamma(c)} H_l(\xi)
 r^{c-l-3/2}K_{c-l-3/2}(r).
\tag{3}
\]

Insert the Laplace integral for \((1+|x|^2)^{-c}\) and transform each Gaussian. Differentiating the transformed Gaussian by \(H_l(i\nabla_\xi)\) supplies the factor \((-i)^l(2t)^{-l}H_l(\xi)\), since harmonicity cancels every trace term. The remaining integral is the Gaussian integral representation of \(K_{c-l-3/2}\). The same calculation holds in tempered distributions for \(\operatorname{Re}c>0\) and gives the displayed function on any shell bounded away from zero. The physical velocity scaling \(a(y)=(A/\Lambda)V(y/\Lambda)\) gives \(\widehat a(\xi)=A\Lambda^2\widehat V(\Lambda\xi)\). The rotational differential residual at physical scale \(A/\Lambda^3\) has the same Fourier form, with multiplier \(A\) and argument \(\Lambda\xi\). Apply \(\mathbb P(\Omega)\) to any residual or source coefficient before the radial solve.

For a shell with \(r\ge\kappa_->0\), compute \(K_\nu(r)\) by \(\int_0^\infty e^{-r\cosh t}\cosh(\nu t)\,dt\). Put \(b=|\operatorname{Re}\nu|\), \(d=\kappa_-/2\), and choose \(T\) with \(d e^T>b\). The omitted absolute integral is at most \(e^{-d e^T+bT}/(d e^T-b)\), by the decreasing slope of the exponent for \(t\ge T\). For \(\Gamma(c)\), write \(a=\operatorname{Re} c>0\); in its defining integral the cutoff at \(t<\varepsilon\) costs at most \(\varepsilon^a/a\), and the cutoff at \(t>R>\max(a-1,0)\) costs at most \(R^{a-1}e^{-R}/[1-\max(a-1,0)/R]\). Integrating over the remaining compact intervals with validated quadrature and enclosing \(\Gamma(c)\) away from zero would give certified Fourier data for the residual and the center.

For a velocity shell spectrum the Cartesian expansion can be bypassed. In the mode \(Y=Y_l^m\), put \(J=l(l+1)\), \(X=e_r\times\nabla_S Y\), let \(R\) be the coefficient of \(rU_r\), and let \(h\) be the velocity coefficient along \(X\). The mode is \(\operatorname{curl}(-R X/J)+hX\), since the remaining poloidal tangential coefficient is fixed by solenoidality. Every Cartesian component of \(X\) is an angular rotation derivative of \(Y\) and remains in scalar degree \(l\). So both radial coefficients can use (3) directly. Write \(\mathcal H_l\) for the unitary scalar radial transform in degree \(l\), including the factor \((-i)^l\). On a Fourier shell of radius \(q\), the poloidal and toroidal components are \(i q\,\mathcal H_l[R]\nabla_S Y/J\) and \(\mathcal H_l[h]X\). Their contribution to \(q^4\|\widehat U(q\cdot)\|_2^2\) is

\[
 q^4\|Y\|_2^2\left(q^2|\mathcal H_l[R]|^2/J+J|\mathcal H_l[h]|^2\right).
\]

Distinct harmonics are orthogonal, and conjugate time modes have equal squared norms. The terminal spectrum follows by the homogeneous scalar multipliers in [ProfileFourier.md](ProfileFourier.md#a-certified-error-bound-for-a-candidate), using powers \(a=2i\zeta\) for \(R\) and \(a=1+2i\zeta\) for \(h\). For real, unchirped modes with \(R=R_0 r^l/(1+r^2)^{l/2}\) and \(h=h_0 r^l/(1+r^2)^{(l+1)/2}\), the ratios to the transformed homogeneous coefficients are \(q^\beta K_\beta(q)/(2^{\beta-1}\Gamma(\beta))\) with \(\beta=(l+3)/2\) and \((l+2)/2\), respectively. Each starts at one and decreases strictly, since \((q^\beta K_\beta)'=-q^\beta K_{\beta-1}<0\). The same contraction holds for nonnegative mixtures of rescaled versions of each radial coefficient with a common complex amplitude. These filters cannot supply the Fourier shell amplification required by the exact profile energy identity. [Bessel derivative and integral formulas](https://dlmf.nist.gov/10.29) · [Fourier shell criterion](ProfileFourier.md#a-fourier-shell-must-exceed-the-terminal-trace-spectrum)

For a spectral matrix entry one can use (3) in a convolution with the compact Fourier support of the basis. In the center transform, the near-origin singularity is integrable. From the Bessel integral and \(\cosh t\ge e^t/2\), for \(b>0\) one has \(|K_\nu(r)|\le (2/r)^b\Gamma(b)\). For \(b=0\) the same substitution yields \(|K_\nu(r)|\le1+\log(2/r)\) for \(0<r\le1\). In (3), the net radial exponent from the first bound is \(\operatorname{Re}c-3/2-|\operatorname{Re}c-l-3/2|\). It is at least \(-2\) since \(2\operatorname{Re}c-l\ge1\). The logarithmic case has the radial prefactor \(r^l\). Thus \(|\widehat a(\xi)|\le C|\xi|^{-2}\) on the unit ball, with an explicit constant from the finite coefficients. Omitting \(|\xi|<\varepsilon\) in the center transform costs at most \(4\pi C\varepsilon\) in Fourier \(L^1\) and \(2\pi C\varepsilon^2\) after a spatial derivative. Young's inequality bounds both convective errors on the finite input spectral shells. For the term in which the derivative lands on \(a\), use \(\|w\|_2\le\kappa_-^{-1}\|w\|_H\) on those shells. This gives a second finite quadrature route for the matrix entries using the exact rational ansatz.

## A nonlinear residual and a period test

Write \(Z=C_tH\cap L^2_t\dot H^2\) with its two norms combined by maximum. For a period below two, the free energy estimate with \(\sigma=1/4,\vartheta=1\) gives \(\|R_\omega\|_{Y\to Z}\le\sqrt2\). For data \((R_\omega f,0)\) in (2), the equation \(w=R_\omega(f-C_a w+e\lambda)\) gives the strengthened correction bound

\[
\|(w,\lambda)\|_{Z\times\mathbb R}\le D\|f\|_Y,
\qquad D=\max\{B,\sqrt2[1+B(M+\|e\|_Y)]\}.
\tag{4}
\]

Let \(G_\omega(a)=\partial_t a-L_0a+\mathbb P[(a\cdot\nabla)a]\) with the time derivative at period \(2\pi/\omega\). The pressure-projected residual is in \(Y\) for the matching trial tails. Let \((w_0,\lambda_0)\) solve (2) with data \((-R_\omega G_\omega(a),0)\). Put \(K=C_{\rm Sob}^{3/2}\), which bounds the quadratic convection from \(Z\times Z\) to \(Y\) by the spatial interpolation estimate. If

\[
\|(w_0,\lambda_0)\|_{Z\times\mathbb R}+D K r^2\le r,
\qquad 2DKr<1,
\]

the correction equation contracts in the radius-\(r\) ball and solves \(G_\omega(a+w)=\lambda e\), \(\ell(w)=0\). Moreover \(|\lambda-\lambda_0|\le D K r^2\). If these checks hold uniformly on a period bracket and the endpoint values of \(\lambda_0\) have opposite signs and magnitudes exceeding \(DKr^2\), continuity gives a zero of \(\lambda\). A bound \(\sup_t\|a(t)\|_H>r\) throughout the bracket excludes the zero profile. The resulting periodic unforced profile gives the premise of the whole-space breakdown implication. [Breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

For a frequency bracket, use a common phase circle and vary the radial logarithmic phase **in the vector potentials before taking their curls**. This preserves incompressibility. For example, if \(v_n(x)\) is the solenoidal complex spatial coefficient at \(\omega_0\), one smooth potential is

\[
P_n(x)=-x\times\int_0^1 t v_n(tx)\,dt .
\]

The curl identity follows by integrating \(\partial_t(t^2v_n(tx))\). Use \(e^{in\theta}\operatorname{curl}(e^{-in(\omega-\omega_0)\log(1+|x|^2)}P_n(x))\) for the corresponding harmonic at \(\omega\). The radial integral of \(rv_n(r\Omega)\) shows that \(P_n\) has a degree-zero leading term with phase \(r^{-2in\omega_0}\) and a remainder of order \(r^{-1}\). The family consequently has the phase-matched degree \(-1\) velocity tail with an \(O(r^{-2})\) remainder and corresponding differentiated bounds. The leading similarity terms cancel. The residual is continuous in \(Y\) by dominated convergence, since \(r^{-2}\) is square integrable in the exterior. The potential construction commutes with proper rotations and respects conjugation of the temporal coefficients.

The unweighted operator \(C_a:X\to Y\) is norm-continuous because its coefficients and their first derivatives are continuous on compact balls and uniformly decay in the sup and weighted sup bounds for \(M\). The estimates for the weighted sources stay uniform on a compact bracket. For low temporal harmonics, the resolvent identity and the \(H\to H\) free bound of four give norm continuity from \(L^2_y\) to \(H\). Estimate (15) makes the discarded time part uniformly small, so \(T_\omega\) is norm-continuous. The free inverse is strongly continuous from \(Y\) to \(Z\): first restrict to finitely many temporal harmonics, apply the resolvent identity and the free \(H\to H\cap\dot H^2\) estimate from the same radial energy identity, then use uniform \(Y\to Z\) bounds and density. The resulting linear correction map and the nonlinear contractions are continuous at fixed data after identifying periods by their common phase. The uniform contraction factor gives continuity of the resulting scalar \(\lambda\).

The finite inverse check and endpoint sign test remain to be evaluated on an actual trial.

## Pressure-independent bounds in the free-inverse norm

The residual driving the linear correction is \(w=R_\omega F\) in \(X\), where \(F\) is a pressure-independent representative of the momentum residual. This norm can be bounded from below by a weak test in physical space. Write \(\mathcal L=\partial_t-L_0\). For any smooth phase-periodic \(\eta\) with sufficient spatial decay, take the solenoidal test \(\operatorname{curl}\eta\). The spatial and periodic time adjoint satisfies

\[
\mathcal L^*\operatorname{curl}\eta
=\operatorname{curl} D^*\eta,
\qquad D^*\eta=-\partial_t\eta-\Delta\eta-\tfrac12\eta-\tfrac12y\cdot\nabla\eta .
\]

Indeed the spatial adjoint of \(\frac12y\cdot\nabla\) is \(-\frac32-\frac12y\cdot\nabla\), and moving the dilation past curl adds one derivative weight. Curl is self-adjoint for these pairings. Therefore

\[
|\langle F,\operatorname{curl}\eta\rangle_Y|
=|\langle \operatorname{curl}w,D^*\eta\rangle_Y|
\le \|w\|_X\|D^*\eta\|_Y .
\tag{5}
\]

For the rational tests below, \(\eta\) decays at least as \(\rho^{-2}\) and \(\operatorname{curl}\eta\) as \(\rho^{-3}\). The equality follows first with cutoffs and then in the limit, since the cutoff derivatives in \(\mathcal L^*\) have vanishing contribution in the dual gradient norm. In detail, use \(\operatorname{curl}(\chi_R\eta)\) as the cutoff test so it stays solenoidal, and \(D^*(\chi_R\eta)\to D^*\eta\) in \(Y\) by the tail decay. The bilinear identity uses \(\|\operatorname{curl}w\|_Y=\|w\|_X\) for solenoidal \(w\). Pressure drops out of (5).

At the trial scale \(a(y)=(A/\Lambda)V(y/\Lambda)\), let \(R\) be the dimensionless rotational residual and take the test from a dimensionless solenoidal \(\eta_*\) evaluated at \(y/\Lambda\). The dimensionless adjoint denominator is

\[
B_*= -\Lambda^2\bigl(\partial_t+\tfrac12+\tfrac12x\cdot\nabla\bigr)\eta_*
       +\operatorname{curl}\operatorname{curl}\eta_* .
\]

In a single Fourier pair the lower bound is \(A\pi/\sqrt\Lambda\) times \(|\operatorname{Re}\langle R,\operatorname{curl}\eta_*\rangle|/\|B_*\|\), where the dimensionless spatial integrals are divided by \(\pi^2\). Squared lower bounds add over distinct azimuthal and temporal sectors, with the conjugation and reflection multiplicities. The code selects a rational linear combination of solenoidal tests using a meridional quadrature for the Gram matrix and the pairing. It then integrates the chosen numerator and denominator by exact rational beta recurrences. Only pairs contributing to the selected force coefficient are expanded. The resulting enclosure does not depend on quadrature accuracy in selecting the test. [Reproduce the lower bound](preconditioned_profile_residual.py)

For the exact outward-fitted velocity, the fundamental group alone gives \(\|R_\omega F\|_X\ge11{,}912\). This bound uses the reflected and conjugated copies of \((m,n)=(19,1)\). It remains at least \(11{,}911\) when the far-field and phase-energy repairs are taken sufficiently distant. The second-tail repair changes the source in \(Y\) by an arbitrarily small amount. The energy annulus has azimuthal support \(\pm190\), with the other velocity support in \(|m|\le76\) after the tail repair. Neither its mixed convection nor its self convection contributes to the fundamental group, and the free inverse preserves that group. [Exact outward-fit checkpoint](outward-fit-candidate.json)

For the expanded fit at \(\omega=16\), amplitude \(459\), and squared length \(14751803/62500\), the same group gives the exact lower bound \(3813\). The test is selected by quadrature for this length and its two pairings are bounded by rational integration. This is a bound for the original expanded checkpoint. [Expanded checkpoint](expanded-fit-candidate.json) · [Dual verifier](preconditioned_profile_residual.py)

### A dual test in the weighted velocity norm

Take the weight \(\rho(y)=(1+|y|^2)^{-1}\) from the velocity compactness criterion. For \(z=R_\omega F\), use the same solenoidal test \(\operatorname{curl}\eta\) as in (5), and pair directly with the velocity rather than its curl:

\[
\|\rho z\|_Y\ge
\frac{|\langle F,\operatorname{curl}\eta\rangle_Y|}
{\|\rho^{-1}\operatorname{curl} D^*\eta\|_Y}.
\]

One can take rational \(\eta\) with decay \(O(|y|^{-4})\) and its differentiated decay, so the denominator is finite. Cutting off its vector potential test on increasing balls justifies the adjoint equation in this weighted pairing. In dimensionless coordinates \(x=y/\Lambda\), multiply the adjoint test by \(1+\lambda|x|^2\). This preserves the rational polynomial representation of the denominator. The physical velocity-norm conversion factor for one sector is \(|A|\pi\sqrt{\Lambda}\) times the square root of the Fourier multiplicity. The sampled version divides by the weighted norm of the corresponding velocity. [Weighted velocity criterion](ProfileFourier.md#a-compactness-test-using-velocities-and-stresses) · [Weighted dual verifier](preconditioned_profile_residual.py)

On the second enstrophy-adjoint checkpoint at \(\lambda=53\), \(A=459\) and frequency \(16\), the fundamental group has a certified weighted velocity residual of at least \(0.849923\). On the third checkpoint at the same parameters, the steady axisymmetric group alone gives at least \(3.782259\). The verification rounds the square roots of the rational squared lower bounds down to six decimals. The two values are lower bounds on different profiles and sectors. [Second checkpoint](enstrophy-adjoint-step2-candidate.json) · [Third checkpoint](enstrophy-adjoint-step3-candidate.json)

A lower bound \(d>0\) on this defect excludes a pointwise neighborhood at the same period. If \(U\) is exact and the Type I envelope constants of \(U,V\) are \(C_U,C_V\), then

\[
\|(1+|y|)(U-V)\|_\infty\ge
\frac{d}{\sqrt{2\pi}[1+4(C_U+C_V)]}.
\]

Indeed the Hardy-weight stability inequality bounds the weaker defect by \([1+4(C_U+C_V)]\|\rho_1(U-V)\|_Y\). The latter norm is at most \(\sqrt{2\pi}\|(1+|y|)(U-V)\|_\infty\), using \(4\pi\int_0^\infty r^2\,dr/[(1+r)^2(1+r^2)]=2\pi\) and probability measure in phase. The spatial integral follows by partial fractions. An exclusion without a separate envelope bound follows by restricting to a trial ball of radius \(R\) and taking \(C_U\le C_V+R\). [Hardy-weight stability](ProfileFourier.md#a-gradient-bound-for-the-stress-response)

For the core-matched order-seven checkpoint, the steady axisymmetric group alone has a certified weighted velocity defect of at least \(9.768181\) at frequency \(16\), amplitude \(459\) and squared length \(53\). Its Type I envelope is below \(3045\). Thus the pointwise radius \(R=0.00015\) is excluded at the same period, since \(R\sqrt{2\pi}[1+4(6090+R)]<9.768181\). The comparison was checked with the rational bound \(\sqrt{2\pi}<2.507\). This obstruction is for the prescribed candidate and period. [Order-seven checkpoint](rotation-order7-candidate.json) · [Envelope code](profile_angular_cutoff.py)

### The full weighted norm from adjoint tests and gradients

The weighted adjoint denominator can include a gradient. For a solenoidal response \(z=R_\omega F\) and a smooth spatially compact scalar \(\psi\),

\[
\langle F,\operatorname{curl}\eta\rangle_Y
=\langle z,\operatorname{curl}D^*\eta+\nabla\psi\rangle_Y.
\]

The same identity holds for the rational gradients below by a cutoff, since their scalar potentials are \(O(|y|^{-4})\) and \(\rho z\in Y\). The extra term is zero by incompressibility. Thus the denominator may be replaced by \(\|\rho^{-1}(\operatorname{curl}D^*\eta+\nabla\psi)\|_Y\). For each trial test, select a rational gradient that reduces this norm. Multiplying both terms by \(1+\lambda|x|^2\) in dimensionless space preserves the exact rational integration. The new option `--dual-pressure` fits this auxiliary gradient in the denominator. [Implementation](preconditioned_profile_residual.py)

On a manufactured poloidal response at unit squared length, the squared lower bound divided by the exact squared norm upper bound increases from \(0.67575\) to \(0.78486\) when the gradient is included. A pure swirl test gives the same ratio with or without the gradient. This checks the two cases in the exact rational implementation.

With the same gradient adjustment, the steady-flow update of the order-seven profile has a certified steady-sector weighted velocity defect of at least \(7.557231\). Its earlier unadjusted finite-basis quadrature gave a full-score diagnostic of \(6.49447\). The strengthened test gives a rigorous lower bound for the updated profile, and the earlier quadrature remains a sampled diagnostic. [Steady-flow checkpoint](rotation-order7-steady-fit.json)

For the current rotational and reflection symmetries, the supremum of these dual tests over smooth spatially compact \(\eta,\psi\) equals the full \(\|\rho z\|_Y\). To show this, let \(g\in Y\) be orthogonal to every denominator vector and set \(u=\rho^{-1}g\). Orthogonality to gradients gives \(\operatorname{div}u=0\). Orthogonality to the adjoint curl tests gives \(\operatorname{curl}\mathcal L u=0\) distributionally, where \(\mathcal L=\partial_s+\tfrac12+\tfrac12 y\cdot\nabla-\Delta\) is the free velocity operator. Consequently \(\zeta=\operatorname{curl}u\) satisfies \((\partial_s+1+\tfrac12 y\cdot\nabla-\Delta)\zeta=0\).

For each temporal mode \(n\), the spatial Fourier transform of \(\zeta_n\) is tempered. Away from the origin the radial transport equation gives \(e^{r^2}r^{-1+2in\omega}\) times an angular distribution, where \(r\) is Fourier radius. A nonzero angular distribution would violate temperedness by testing on expanding radial shells against an angular test with nonzero pairing. The radial test may cancel the unit-modulus radial phase, and its derivatives grow at most polynomially in the shell radius. Thus the Fourier transform is supported at zero, and \(\zeta_n\) is a polynomial. Its highest homogeneous term of degree \(d\) has coefficient multiplier \(1+d/2+in\omega\) in the equation, so it must vanish. This shows \(\zeta=0\). Then \(u_n\) is curl-free and solenoidal, hence harmonic and polynomial. The condition \(\rho u_n\in L^2\) permits only constants since every polynomial of positive degree grows too fast in the radial integral.

Conversely a spatial constant at each phase is orthogonal to the tests. The gradients integrate to zero. For the adjoint tests \(\mathcal L u\) for a constant spatial mode is a spatial gradient, and each compact solenoidal test has zero spatial integral. Thus the closure of the denominator vectors is the orthogonal complement of the vectors \(\rho(y)c(s)\). The spatial weighted mean \(\int\rho^2z(s,y)\,dy\) is fixed by the cyclic rotations and the half-turn about the horizontal axis. The former force any invariant vector to be vertical, and the latter reverses its vertical component, so the mean is zero. Hence \(\rho z\) lies in the closed span of the denominator vectors and the dual supremum equals the full norm. Without these symmetries the same tests recover the norm after projecting off the weighted spatial constants. Finite computations still give lower bounds from the tests actually integrated.

On a compact family of symmetric weighted responses, a single finite collection of compact tests approximates the full norm uniformly to any prescribed positive absolute tolerance. For each response and period, choose a test with positive denominator whose ratio is within half the tolerance. At fixed test the ratio is continuous near this pair, by weighted Cauchy–Schwarz and the continuous period dependence of the adjoint applied to a smooth test. The corresponding neighborhoods have a finite subcover. This applies to the stress-parametrized compact families after undoing the radial phase, since that phase change is jointly continuous in the weighted \(L^2\) norm on such families by dominated convergence and strong continuity of temporal translations. The argument provides no count or quadrature bound for a particular finite basis. [Stress-parametrized trials](WeightedVelocityCertificate.md#residual-tests-on-profiles-parametrized-by-stress)

The compact tests can be approximated in the denominator norm by rational tests of the same general form as the verifier. First truncate the Fourier series of the smooth compact potentials in time. In the dimensionless spatial variables set \(X=x/\sqrt{1+|x|^2}\) and \(t_0=1-|X|^2\). At any fixed harmonic, remove the factor \(t_0^{in\omega}\) of the chosen radial phase and divide the remaining compactly supported potential by \(t_0^2\). This gives a smooth function of \(X\) supported in the interior of the unit ball. Approximate it and its first three derivatives uniformly by rational polynomials on the closed ball. For example, extend the compact function by zero, convolve with a Gaussian, and approximate the resulting Gaussian kernel by its power series uniformly with three derivatives on the compact domain. Round the resulting finite coefficients to rationals.

On multiplying back by \(t_0^{2+in\omega}\), an approximation error of size \(\epsilon\) in the three derivatives gives spatial derivatives of order \(j\le3\) bounded by \(C_{n,\omega}\epsilon(1+|x|)^{-4-j}\). This follows from the chain rule and the decay of the derivatives of \(X\) and \(t_0\). The curl, drift, heat, and gradient terms in the denominator then converge after multiplication by the inverse weight, since the slowest error there is \(O(\epsilon(1+|x|)^{-3})\). A polynomial monomial in \(X\) yields a half-integer power of \(t_0\) times an ordinary spatial monomial. Its finite azimuthal decomposition gives exactly the type of coefficient used in the rational tests. Selecting the relevant azimuthal and temporal indices and applying the half-turn symmetry preserves convergence. Thus expanding the rational test space can approximate the full dual norm from below. The current fixed test basis only covers a finite portion of this space.

### Dual tests in the Hardy-weighted velocity norm

The stronger multiplier \(\rho_1(y)=(1+|y|^2)^{-1/2}\) is the one in the weighted local-inverse certificate. For a solenoidal response \(z=R_\omega F\), the same integration by parts gives a lower bound on \(\|\rho_1 z\|_Y\) by the ratio with numerator \(|\langle F,\operatorname{curl}\eta\rangle_Y|\) and denominator \(\|\rho_1^{-1}(\operatorname{curl}D^*\eta+\nabla\psi)\|_Y\). [Weighted local inverse test](WeightedVelocityCertificate.md#sufficient-inequalities-for-an-exact-unforced-profile)

The denominators from smooth compact tests are dense in \(Y\) in this stronger weight. An orthogonal vector \(g\) still gives the tempered field \(u=\rho_1^{-1}g\) with zero divergence and \(\operatorname{curl}\mathcal L u=0\). The Fourier argument above again forces \(u\) to be a spatial polynomial at each temporal mode. A nonzero polynomial of degree zero or higher fails \(\rho_1u\in L^2\) in dimension three. Thus the orthogonal complement is trivial. Orthogonal projection of the tests onto a rigidly rotating Fourier branch preserves this conclusion there, including when the steady mean has both vertical parities.

At physical squared length \(\lambda\), the exact dimensionless denominator square for \(B=\operatorname{curl}D^*\eta+\nabla\psi\) is

\[
\|B\|_Y^2+\lambda\|r_\perp B\|_Y^2+\lambda\|x_3 B\|_Y^2.
\]

It uses the same rational beta integrals as the earlier verifier. Sampled pressure selection uses the multiplier \(\sqrt{1+\lambda|x|^2}\) on each test action and auxiliary gradient. The exact step keeps the fitted gradient as a rational field and integrates the three squares above. The radial denominator was checked against the exact example \(B=(1+|x|^2)^{-2}e_3\), for which the square is \(\pi^2(1+\lambda)/8\). Use the Hardy weight with the weighted velocity option, and enlarge the radial windows when comparing narrow and broad finite tests. [Exact denominator and test selection](preconditioned_profile_residual.py)

To normalize by the actual Hardy norm of the trial, set \(t=(1+|x|^2)^{-1}\), so its squared weight is \(t/(\lambda+(1-\lambda)t)\). With \(q=(\sqrt\lambda-1)/(\sqrt\lambda+1)\), the last factor after removing \(t\) has the absolutely convergent expansion

\[
\frac{1}{\lambda+(1-\lambda)t}
=\frac1{\sqrt\lambda}\left(1+2\sum_{k\ge1}q^k T_k(2t-1)\right).
\]

This is the Poisson kernel identity on substituting \(2t-1=\cos\vartheta\). Rational enclosures for \(\sqrt\lambda\) bound each coefficient, and the tail after degree \(N\) is at most \(2|q|^{N+1}/(\sqrt\lambda(1-|q|))\). The same radial moment integration as for the Gaussian core integrates the enclosed squared norm, including the axisymmetric velocity. At squared length \(29.22054\), the retuned trial has exact Hardy norm in \([220.451508,220.456395]\), while its steady free-inverse Hardy residual is at least \(350.111682\). That proves an exact relative lower bound exceeding \(1.588\). [Trial Hardy norm](hardy_center_certificate.py) · [Retuned rational shape](rotation-order7-rigid-balanced-varied-shape.json)

### A relative bound uniform in length from enstrophy

Take the dimensionless test \(\eta_*=\Omega=\operatorname{curl}V\) in (5). Write \(g=\|\Omega\|_Y^2\), \(p=\|\Delta\Omega\|_Y\), and \(d=\|D_s\Omega\|_Y\), with dimensionless integrals divided by \(\pi^2\). The numerator is the exact enstrophy defect \(e_0+\lambda g/4\), where \(e_0\) is its value at zero squared length \(\lambda=\Lambda^2\). The denominator in (5) obeys

\[
\|-\lambda D_s\Omega-\Delta\Omega\|_Y^2
=p^2+\lambda^2d^2-\frac{\lambda}{2}\|\nabla\Omega\|_Y^2 .
\]

The cross term follows by commuting the gradient with \(D_s\), integrating in phase and using \(x\cdot\nabla\)'s adjoint in three spatial dimensions. The phase-matched tails justify integration after spatial cutoff. Consequently, if \(e_0>0\) and \(V\) is nonzero,

\[
\frac{\|R_\omega F\|_X}{\|a\|_X}
\ge \frac1{\sqrt g}\min\left\{\frac{e_0}{p},\frac{g}{4d}\right\}
\qquad (\lambda>0).
\]

Indeed, if \(b=\min(e_0/p,g/(4d))\), then \(e_0+\lambda g/4\ge b(p+\lambda d)\ge b\sqrt{p^2+\lambda^2d^2}\). The factor \(|A|\pi/\sqrt\Lambda\) in (5) cancels the velocity normalization. This gives a relative obstruction that persists through arbitrary positive dilations of the fixed shape at the same amplitude. A rigorous lower endpoint for \(e_0\) comes from exact enstrophy integration, and the dual calculation needs only the velocity coefficients. [Enstrophy and adjoint scripts](length_scale_fit.py)

For the expanded checkpoint at \(A=459,\omega=16\), use \(e_0\ge1453.85078\) from the exact enstrophy calculation. Exact adjoint norms then give a uniform relative lower bound of \(0.29660563\) at every \(\lambda>0\). [Expanded checkpoint data](CounterrotatingProfile.md#varying-the-physical-length-scale)

When comparing different physical lengths, the free-inverse residual needs a normalization. For fixed dimensionless shape \(V\) and amplitude \(A\ne0\), put \(a_\Lambda(y)=(A/\Lambda)V(y/\Lambda)\). At fixed period, the normalized difference satisfies

\[
\frac{\|R_\omega G_\omega(a_\Lambda)-a_\Lambda\|_X}{\|a_\Lambda\|_X}
\le \frac{|A|}{\Lambda}\frac{\|(V\cdot\nabla)V\|_Y}{\|V\|_X}.
\]

Indeed the inverse cancels the linear action exactly and has norm at most one on the convection source. The source norm scales like \(A^2\Lambda^{-3/2}\), and the gradient norm scales like \(|A|\Lambda^{-1/2}\). Thus the absolute free-inverse residual tends to zero as \(\Lambda\to\infty\) while its ratio to the trial gradient norm tends to one. A small absolute score along that path alone cannot locate a nonzero solution.

The sharp bound \(\|R_\omega\|_{Y\to X}\le1\) gives an upper bound from any certified projected momentum residual. It also permits testing an approximate inverse response: for a solenoidal trial response \(w_a\),

\[
\|R_\omega F-w_a\|_X\le \|\mathbb P(F-\mathcal L w_a)\|_Y.
\]

Thus a projected residual audit can validate a primal response and tighten both sides of (5). If \(a+z\) is an exact solution at the trial period and \(r=\|z\|_Z\), its correction necessarily satisfies

\[
\|R_\omega F\|_X\le (1+M)r+Kr^2.
\tag{6}
\]

This follows by expanding the exact equation and using the bounds for \(T_\omega\), \(R_\omega\) and the quadratic convection. One can use \(K<2\) from an elementary Sobolev bound. For a compactly supported scalar \(g\), \(|g(x)|\le\tfrac12\int_{\mathbb R}|\partial_i g|dx_i\) in each direction. Multiply the three inequalities, take the square root and integrate by two applications of Cauchy–Schwarz to obtain \(\|g\|_{3/2}\le\tfrac12\prod_i\|\partial_i g\|_1^{1/3}\). Apply it to \(g=|v|^4\) and use Hölder and the arithmetic-geometric mean inequality on the derivative norms. This gives \(C_{\rm Sob}\le2/\sqrt3\) and hence \(K=C_{\rm Sob}^{3/2}<2\). Formula (6) can exclude a correction ball at a fixed period if a certified lower bound from (5) exceeds the right side.

The bound \(M\) in (6) can use the unweighted Sobolev estimate \(\|a\|_\infty+C_{\rm Sob}\|\nabla a\|_3\). Put \(B_t=\|\nabla a\|_2\), \(D_t=\|\Delta a\|_2\). Fourier Cauchy–Schwarz with weight \(D_t^2|\xi|^2+B_t^2|\xi|^4\) gives \(\|a\|_\infty\le (2\pi)^{-1/2}\sqrt{B_tD_t}\), since the integral of the inverse weight equals \(2\pi^2/(B_tD_t)\). Interpolation gives \(\|\nabla a\|_3\le C_{\rm Sob}^{1/2}\sqrt{B_tD_t}\). Thus one may take \(M\le(33/20)\sqrt{(\sup B_t)(\sup D_t)}\), using \((2\pi)^{-1/2}<2/5\) and \(C_{\rm Sob}^{3/2}<5/4\). For the rational trial, group the curl and double-curl norms by temporal harmonic, use azimuthal orthogonality in each group and sum its norm over the harmonics. Exact beta integrals enclose the resulting time-uniform bounds. [Reproduce the convective bounds](profile_angular_cutoff.py)

For the outward fit this gives \(\sup B_t<9384\), \(\sup D_t<4497\), and \(M<10{,}718\) using the sharper rational bounds before rounding the displayed derivative norms. The direct weighted estimate gives \(M_1<956{,}309\) for the first spatial moment. For \(r=1.11\), the right side of (6) is below \(11{,}901\). The lower bound of \(11{,}912\) therefore excludes an exact periodic solution within \(Z\)-distance \(1.11\) of this trial at the trial period. This exclusion also holds after sufficiently distant repairs. Their contributions to the uniform gradient and Laplacian norms tend to zero, so the strict bound on \(M\) persists along with the fundamental residual lower bound of \(11{,}911\).

For a rational primal response, the free differential action \(\mathcal Lw_a\) is solenoidal. Thus the decrease in the squared projected residual on passing from \(F\) to \(F-\mathcal Lw_a\) equals

\[
2\operatorname{Re}\langle F,\mathcal L w_a\rangle_Y-\|\mathcal L w_a\|_Y^2 .
\]

One can select \(w_a\) by least squares on the span of these free actions without choosing a pressure. The code then verifies the decrease and the gradient norm of the rational response by exact integrals. Subtract the certified decrease from an existing squared upper bound on the projected residual. Its square root bounds the error in the primal response by the free norm bound of one. This uses the original pressure certificate only through its upper bound and improves the estimate when the response captures a substantial portion of the residual.

## Polynomial quadrature without multiplying out the enstrophy integrand

For the rational, phase-chirped checkpoints, the phase-averaged enstrophy integrals can be evaluated by exact-degree tensor-product quadrature. This offers an alternative to forming the densely expanded cubic polynomial before beta integration.

Let \(\rho\) be the spherical radius, \(\mu=z/\rho\), and \(u=(1+\rho^2)^{-1/2}\). The spatial volume after azimuthal averaging is \(2\pi\sqrt{1-u^2}\,u^{-4}\,du\,d\mu\) on \(0<u<1\), \(-1<\mu<1\). A compact monomial \(t^b r^k z^j\) becomes

\[
 u^{2b-k-j}(1-u^2)^{(k+j)/2}(1-\mu^2)^{k/2}\mu^j .
\]

Only triads whose temporal indices sum to zero contribute, and their radial chirps cancel. The cylindrical parities ensure the product power of \(r\) is even for each scalar contraction. Products with odd total axial power integrate to zero by angular symmetry, so after even axial averaging the angular factor is a polynomial in \(\mu\) and the radial factor is a polynomial in \(u\). In a gradient square we distribute the volume factor \(u^{-4}\) as \(u^{-2}\) to each vorticity factor. In the cubic pairing \(\langle\operatorname{curl}^2 V,\operatorname{curl}V\times V\rangle\), distribute it as \(u^{-2},u^{-1},u^{-1}\) to the three fields. The individual compact powers are then nonnegative, so the formulas can be evaluated at \(u=0\). The degree bound for each product in \(u\) is \(2\sum b-4\). In \(\mu\) it is \(\sum(k+j)\). The same distribution works for the square of \(\operatorname{curl}^2V\).

If \(P(u)\) is such a radial polynomial after angular parity projection, its even part integrates against \(\sqrt{1-u^2}\) on \([0,1]\) by half of the even weighted integral on \([-1,1]\). Write the odd part as \(uQ(u^2)\). Its integral is \(\tfrac12\int_0^1 Q(t)\sqrt{1-t}\,dt=\int_0^1 v^2 Q(1-v^2)\,dv\), again half of an even polynomial integral over \([-1,1]\). The latter values can be evaluated from the difference of the product evaluated at \(\pm\sqrt{1-v^2}\), divided by twice \(\sqrt{1-v^2}\), with the derivative at zero used at the endpoint. The factors can therefore be evaluated individually at each node, with the degree proof supplying exact quadrature for the product.

All three one-dimensional polynomial integrations can use the nodes \(\cos(\pi j/N)\) with \(N\) at least the corresponding degree. Invert the finite cosine transform to obtain the Chebyshev coefficients, retaining half weight on the two endpoint indices. For ordinary measure the Chebyshev moment of \(T_k\) is zero for odd \(k\) and \(2/(1-k^2)\) for even \(k\). For the weight \(\sqrt{1-u^2}\) it is \(\pi/2\) at \(k=0\), \(-\pi/4\) at \(k=2\), and zero otherwise. These moments follow directly from \(u=\cos\theta\). Consequently rational enclosures of the node cosines, square roots, and trial evaluations suffice to enclose the exact spatial integrals. This reduces the calculation to interval evaluation of sampled factors and removes the cubic symbolic expansion. The degree argument is independent of grid convergence.

The independently implemented factor quadrature checks real conjugacy, solenoidality, radial and angular parity, and the necessary polynomial degree limits. For the order-seven checkpoint its surviving radial products are even. It uses the positive half of the Gauss–Chebyshev rule of the second kind, with \(124\) nodes on the full doubled radial interval, and the cosine-angle rule with \(72\) intervals. The checked degree bounds are \(239\) radially and \(66\) angularly. Fixed-point interval arithmetic at 320 bits encloses the nodes, weights, and factored evaluations, with integer rounding out at every elementary operation. In units of \(\pi^2\), the outputs are

| Moment | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Gradient square | 1.721624499695 | 1.7216244996951 |
| Laplacian square | 31.5589714075204 | 31.5589714075205 |
| Unit-amplitude nonlinear production | 0.1183381831826 | 0.1183381831827 |

These agree with separate beta integration of the expanded products. The axisymmetric manufactured swirl and a solenoidal mean-and-wave example with nonzero production also agree with their beta-integral values. The node routine separately checked all ordinary moments through degree 72 and the first 35 even weighted radial moments. [Factor quadrature](interval_enstrophy_quadrature.py) · [Node construction and checks](exact_profile_quadrature_nodes.py) · [Checkpoint](rotation-order7-rigid-energy-enstrophy-fit.json)
