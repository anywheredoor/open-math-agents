# A quantitative tail test for a backward self-similar profile

This calculation applies to the smooth backward discretely self-similar profiles in the Alpöge–Buckmaster route to unforced blow-up. The test gives a necessary condition and an explicit error for annular integrals. It does not construct a profile. [Alpöge–Buckmaster, Section 1 and Appendix C](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

Fix unit viscosity. Let \(W(s,y)\) and \(q(s,y)\) be a smooth solution of the similarity equations, and suppose \(W(s+S,y)=Q W(s,Q^{-1}y)\) for \(S>0\) and an orthogonal map \(Q\). Assume the bounds in `Breakdown.PeriodicSimilarityProfileExists`, with constant \(C>0\). Use the operator norms for the first and second derivatives. Set \(\lambda=e^{S/2}>1\) and \(M=4C+C^2\).

## The annular test

There is a continuous terminal trace \(U_*\) on \(\mathbb R^3\setminus\{0\}\). Put

\[
A=\int_{1\le |x|\le\lambda}|U_*(x)|^3\,dx.
\]

For every \(s\in\mathbb R\) and \(r>0\),

\[
\left|\int_{r\le |y|\le\lambda r}|W(s,y)|^3\,dy-A\right|
\le 6\pi C^2 M(1-\lambda^{-2})r^{-2}.
\tag{1}
\]

If \(W\) is nonzero, then \(A>0\). In particular the exact profile has logarithmically divergent strong \(L^3\) mass on expanding balls. In physical variables the divergence occurs on any fixed ball about the singular point. With terminal time set to zero,

\[
\int_{|x|\le 1}|u(t,x)|^3\,dx
 = \frac{A}{S}\log\frac1{-t}+O(1) \qquad (t\uparrow 0).
\tag{2}
\]

## Derivation of the error bound

Let \(a=\sqrt{-t}\) and set \(u(t,x)=a^{-1}W(-\log(-t),x/a)\), with physical pressure \(p(t,x)=a^{-2}q(-\log(-t),x/a)\). Then \(u,p\) solve the unforced equations for \(t<0\). Scaling the assumed derivative bounds through the equation gives

\[
|u(t,x)|\le C/(|x|+a),\qquad
|\partial_t u(t,x)|\le (3C+C^2+C)/(|x|+a)^3.
\]

The three terms on the right bound the Laplacian, convection and pressure gradient. For \(x\ne 0\), integrate the time derivative to obtain \(U_*(x)=\lim_{t\uparrow 0}u(t,x)\) and \(|u(t,x)-U_*(x)|\le M(-t)|x|^{-3}\). Convergence is uniform on compact subsets away from zero. Returning to similarity variables gives

\[
|W(s,y)-H_s(y)|\le M|y|^{-3},\qquad H_s(y)=e^{-s/2}U_*(e^{-s/2}y).
\]

The discrete symmetry passes to the limit as \(U_*(x)=\lambda Q U_*(\lambda Q^{-1}x)\). Consequently \(r^3\int_{\mathbb S^2}|U_*(r\omega)|^3\,d\omega\) is periodic in \(\log r\) with period \(\log\lambda\). Its integral over any one logarithmic period is \(A\). A dilation in \(y\) therefore gives \(\int_{r\le|y|\le\lambda r}|H_s(y)|^3\,dy=A\) for every \(r,s\).

Both \(|H_s|\) and \(|W|\) are bounded by \(C/|y|\). Factoring the difference of cubes gives \(\big||W|^3-|H_s|^3\big|\le 3C^2M|y|^{-5}\). Integrating over the shell yields (1). Summing over shells with radii \(1,\lambda,\lambda^2,\ldots\) gives \(\int_{|y|\le R}|W(s,y)|^3\,dy=(A/\log\lambda)\log R+O(1)\), uniformly in \(s\). The core and any leftover partial shell have uniformly bounded integrals. Rescale with \(R=(-t)^{-1/2}\) to obtain (2). The same argument works on any fixed ball centered at zero.

## Why the limit is positive for a nonzero profile

If \(A=0\), continuity and the discrete symmetry imply \(U_*=0\) off the origin. The estimate above then gives \(|W(s,y)|\le M|y|^{-3}\) outside the unit ball, so \(\sup_s\|W(s)\|_{L^3}<\infty\) and \(\sup_{t<0}\|u(t)\|_{L^3}<\infty\).

To check the hypotheses of the local endpoint regularity theorem on \(B_1\times(-1,0)\), the bound on \(u\) gives a uniform local \(L^2\) bound. The spatial gradient estimate gives \(\int_{B_1}|\nabla u|^2=O(a^{-1})\), which is time integrable. The pressure gradient bound implies that for each \(t<0\) the pressure has a direction-independent limit at spatial infinity. Subtract this function of time. Integrating the radial derivative bounds the resulting pressure by \(C/(2(|x|+a)^2)\). Its \(L^{3/2}\) spatial integral on \(B_1\) is \(O(1+|\log a|)\), also time integrable. The endpoint theorem thus gives boundedness in a smaller cylinder touching \((0,0)\). [Escauriaza–Seregin–Šverák, Theorem 1.4](https://www.mathnet.ru/links/9be8004cf2be198cd1f6f6011fa93ed7/rm609_eng.pdf)

If \(u(t_0,x_0)\ne 0\), discrete self-similarity gives \(|u(\lambda^{-2n}t_0,\lambda^{-n}Q^n x_0)|=\lambda^n|u(t_0,x_0)|\). The sequence enters that smaller cylinder and contradicts boundedness. Hence \(A=0\) forces \(W=0\).

## Transfer to the solutions constructed from a profile

Conditionally on Theorem 1.1 of Alpöge–Buckmaster, the same coefficient gives a logarithmic lower bound for the actual finite-energy or periodic solution, even though the theorem estimates the error in \(\dot H^1\) or local \(H^1\). Write \(\tau=T-t\), let \(v\) be the solution constructed there, and write \(u_*\) for the exact self-similar flow. For the \(0<\kappa<1/4\) in the theorem choose a physical radius \(\rho=\tau^{1/2-2\kappa}\). In the periodic case \(B_\rho\) eventually lies inside \(B_{1/16}\), where the theorem gives the comparison. The Sobolev inequality on the whole space or on that fixed comparison ball, followed by Hölder, gives

\[
\|v-u_*\|_{L^3(B_\rho)}\lesssim \rho^{1/2}\tau^{\kappa-1/4}=1.
\]

Here the whole-space use of the homogeneous Sobolev inequality uses the \(L^6\) representative. The profile has \(L^6\) slices and the solution constructed on \(\mathbb R^3\) has finite energy and square-integrable gradient, so their difference is in \(L^6\). The similarity radius for \(B_\rho\) is \(\tau^{-2\kappa}\). Thus \(\int_{B_\rho}|u_*|^3=(4\kappa A/S)\log(1/\tau)+O(1)\). The reverse triangle inequality bounds the difference of the two \(L^3\) norms by a constant. Cubing yields

\[
\int_{B_\rho}|v(t,x)|^3\,dx
=\frac{4\kappa A}{S}\log\frac1\tau+O\!\left((\log(1/\tau))^{2/3}\right).
\]

This gives a positive logarithmic lower bound on every fixed ball about the singular point. It is a consequence of the conditional profile construction and comparison estimate. [Alpöge–Buckmaster, Theorem 1.1](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

### Cylindrically weighted critical norms

The same trace forces growth in the cylindrically weighted norms in Palasek's regularity criterion. Choose an axis invariant as a line under the profile's orthogonal map \(Q\), and let \(r_\perp\) be distance to that axis. For finite \(q\ge3\), define

\[
A_q=\int_{1<|x|<\lambda}r_\perp^{q-3}|U_*(x)|^q\,dx,
\qquad \lambda=e^{S/2}.
\]

The weight is invariant under \(Q\), apart from the prescribed radial scaling, and the complete integrand with volume is scale-invariant. Thus every logarithmic radial period of the terminal trace gives mass \(A_q>0\). At physical radius \(r\ge\sqrt\tau\), the Type I envelope and trace error bound imply that the difference of the two weighted \(q\)-power integrands is at most \(C\tau r^{-5}\). Its spatial integral is bounded uniformly in \(\tau\). The inner ball also contributes bounded weighted mass by the Type I envelope. On the shrinking ball of radius \(\rho=\tau^{1/2-2\kappa}\), the weighted mass of the exact profile is therefore \((4\kappa A_q/S)\log(1/\tau)+O(1)\).

For \(3\le q\le6\), the comparison from Theorem 1.1 transfers this coefficient to the constructed whole-space solution \(v\). On \(B_\rho\), Hölder and the Sobolev comparison give

\[
\|r_\perp^{1-3/q}(v-u_*)\|_{L^q(B_\rho)}
\le C\rho^{1-3/q+3(1/q-1/6)}\|v-u_*(t)\|_6=O(1),
\]

where the radius exponent equals \(1/2\). The error in the \(q\)-power integral for \(v\) is consequently \(O((\log(1/\tau))^{1-1/q})\). For \(q>6\), restrict to the annulus \(\sqrt\tau<|x|<\rho\) and a fixed sector \(r_\perp\ge c|x|\) with nonzero trace mass. Such a sector exists by continuity of the nonzero trace and is invariant under \(Q\). The measure \(r_\perp^{-3}\,dx\) of this region is of order \(\log(1/\tau)\). On it, \(r_\perp v\) has cubic mass at least a positive multiple of \(\log(1/\tau)\), by the same trace comparison at \(q=3\). Hölder in this measure gives \(\|r_\perp^{1-3/q}v\|_q\gtrsim(\log(1/\tau))^{1/q}\). This identifies quantitative growth in every finite cylindrical critical norm with \(q>3\) along the conditional blow-up construction. [Palasek's weighted criterion](https://arxiv.org/abs/2101.08586) · [Alpöge–Buckmaster comparison theorem](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

## The phase of the leading far field

For \(Q=I\), set \(G(\eta,\omega)=e^\eta U_*(e^\eta\omega)\). It is \(S/2\)-periodic in \(\eta\). The uniform vector estimate above gives

\[
rW(s,r\omega)=G(\log r-s/2,\omega)+O(Mr^{-2}).
\]

For any integer \(m\), let \(g_m(\omega)\) be the \(m\)-th Fourier coefficient of \(G\) in \(\eta\) with basis \(e^{4\pi i m\eta/S}\). The time projection of \(rW\) against \(e^{2\pi i ms/S}\) differs from \(e^{4\pi i m\log r/S}g_m(\omega)\) by at most \(Mr^{-2}\), uniformly in angle. Thus multiplying that time projection by \(e^{-4\pi i m\log r/S}\) recovers a common angular coefficient from all sufficiently large radii. This is a phase-sensitive version of the shell test and matches the radial-phase variable in the numerical ansatz. It allows the leading trace to be independent of \(\eta\) even for a time-dependent profile. [Alpöge–Buckmaster, Appendix C.1](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

The trace is divergence-free in distributions by dominated convergence against any compactly supported test function, using the locally integrable bound \(C/|x|\). Splitting \(G\) into its radial and tangential parts gives \((\partial_\eta+1)G_r+\operatorname{div}_{\mathbb S^2}G_T=0\). Thus the limiting Fourier coefficients must satisfy

\[
(1+4\pi i m/S)g_{m,r}+\operatorname{div}_{\mathbb S^2}g_{m,T}=0.
\]

In particular every radial coefficient has zero spherical mean.

## Time dependence in the core

Pineau and Vicol's Theorem 1.9 gives a necessary condition at every phase of a nonzero smooth periodic profile in the Type I class. Suppose \(|W(s,y)|\le C/(1+|y|)\), with the derivative and pressure decay required for the profile construction. The normalized physical pressure stays bounded on their fixed test annulus. In fact, with \(|\nabla W|\lesssim (1+|y|)^{-2}\), the centered pressure from the quadratic stress has \(|P(y,s)|\lesssim (1+|y|)^{-2}\). To see this for \(|y|=R\ge2\), subtract the value of the stress at \(y\) from the principal-value integral on \(|z-y|<R/2\). There the gradient of the stress is \(O(R^{-3})\). For \(|z-y|\ge R/2,\ |z|\le2R\), the kernel is \(O(R^{-3})\) and the mass of the stress is \(O(R)\). The remaining integral is bounded by the integral of \(O(|z|^{-5})\) on \(|z|>2R\). This also fixes a bounded gauge near the origin by the same subtraction on a unit ball.

The theorem and its weighted version in Remark 1.11 then imply there is a number \(b(C)>0\) such that for every phase \(s\) of a nonzero periodic profile,

\[
\int_{\mathbb R^3} |\partial_s W(s,y)|(1+|y|)e^{-|y|^2/8}\,dy\ \ge\ b(C).
\]

To apply the theorem, repeat the same phase at an arbitrarily late similarity time. The theorem uses a ball whose radius grows with that time, so its weighted integral is bounded by the displayed whole-space integral. If it were small enough, the physical velocity would stay bounded at the origin. A nonzero periodic profile instead produces velocities of arbitrarily large magnitude at times and points tending to the origin, by parabolic scaling. The weighted threshold depends on the uniform Type I velocity constant, while the required starting time can depend on the pressure bound. [Pineau and Vicol, Theorem 1.9 and Remark 1.11](https://arxiv.org/html/2607.09619v2)

This condition also constrains the allowed angular structure. At fixed \(C\), the local spatial derivatives of \(W\) on balls are bounded independently of the period. These estimates follow by applying the physical interior estimates at the length \(\sqrt{-t}+|x|\). The pressure representation and interior Poisson estimates then give a uniform bound for \(\partial_s W\) on the whole space and for \(\nabla\partial_s W\) on each fixed ball, using the similarity equation. Let \(\mathcal A\) average simultaneous spatial and vector rotation about the profile axis. If \(W\) is invariant under rotation by \(2\pi/N\), then the rotated values of \(\partial_sW\) at a fixed point have period \(2\pi/N\). Their derivative with respect to the angle is bounded by \(|\partial_s W|+|y||\nabla\partial_s W|\). Averaging over one angular period consequently gives

\[
\|\partial_s W-\mathcal A\partial_s W\|_{L^\infty(B_R)}
\le \frac{C_1(C,R)}{N}.
\]

First choose \(R\) so the uniform Gaussian tail contributes less than \(b(C)/4\), then choose \(N\) large enough that the nonaxisymmetric part on \(B_R\) contributes less than \(b(C)/4\). Thus at sufficiently large \(N\) a nonzero periodic profile must have an axisymmetric component with a positive weighted time derivative at every phase. In particular a steady axisymmetric component cannot support all the temporal motion through arbitrarily high nonaxisymmetric modes at fixed Type I bound. The result gives no numerical cutoff for \(N=19\). [Interior derivative estimates and weighted regularity criterion](https://arxiv.org/html/2607.09619v2)

### A uniform gap from axisymmetry

The axisymmetric Liouville theorem gives a separate constraint, including when the axisymmetric component moves in time. At any fixed Type I constant \(C\), there exist \(R(C)<\infty\) and \(\eta(C)>0\) such that every nonzero exact periodic profile in this class satisfies

\[
\|W(s)-\mathcal A W(s)\|_{L^\infty(B_{R(C)})}\ge\eta(C)
\]

at every phase, with \(\mathcal A\) the rotation average about a fixed axis. The constants can be chosen independently of the period and the axis.

To prove this, suppose such a gap fails. Choose a sequence with a phase having distance at most \(1/j\) on \(B_j\), and shift that phase to similarity time zero. In physical time the phase then occurs at \(t=-1\), and all corresponding exact solutions retain the bound \(C/(\sqrt{-t}+|x|)\). They are singular at \(t=0\) because the periodic profile is nonzero. Local mild existence in \(L^\infty\) has a time interval bounded below by a constant times the reciprocal squared supremum of the initial velocity. Thus each solution has \(\|u_j(t)\|_\infty\ge c/\sqrt{-t}\) for every fixed \(t<0\), with \(c>0\) universal. The Type I bound places points realizing half this lower bound in \(|x|\le(2C/c)\sqrt{-t}\).

On compact negative-time intervals the pointwise Type I bound and interior estimates give a locally uniformly convergent subsequence. The projected heat integral passes to the limit since its time singularity for bounded stresses is integrable and the sources have a common uniform spatial bound on each interval. Thus the limit is a mild solution, retains the Type I bounds, and has \(\|u(t)\|_\infty\ge c/(2\sqrt{-t})\) at every fixed \(t<0\) by the bounded location of the points above. Its slice at \(t=-1\) is axisymmetric because of convergence and the choice of phase. Rotation invariance of the equation and uniqueness on intervals with bounded velocity give axisymmetry for \(-1\le t<0\).

The Type I bound implies \(|u(x,t)|\le C/r_\perp\), where \(r_\perp\) denotes distance to the axis. Theorem 6.1 of Koch, Nadirashvili, Seregin and Šverák gives a uniform bound on the axisymmetric solution up to zero. This contradicts the inherited lower bound. The result includes all periods because the compactness was in physical time, with no periodicity assumption on the limiting solution. [Axisymmetric theorem and its ancient solution argument](https://arxiv.org/pdf/0709.3599)

As a consequence, for each \(C\) there is a finite upper cutoff on the order of a cyclic rotation symmetry of a nonzero Type I periodic profile. Indeed, the angular averaging estimate with \(W\) in place of \(\partial_sW\) makes its deviation from \(\mathcal A W\) on \(B_{R(C)}\) at most \(C_2(C,R(C))/N\) for an \(N\)-fold symmetric profile. This must exceed the positive gap. The cutoff gives a rigorous limitation on increasing the fundamental angular frequency while holding the Type I constant fixed.

The same compactness argument also gives a conditional regularity test for general smooth mild solutions on \(\mathbb R^3\times(-1,0)\) with \(|u(x,t)|\le C/(\sqrt{-t}+|x|)\). If such a solution is singular at zero, then for every \(-1/2<t<0\) the rescaled slice \(\sqrt{-t}\,u(\sqrt{-t}\,y,t)\) must stay a positive distance from axisymmetry on a fixed ball, with constants depending only on \(C\). Indeed, rescale any sequence of offending slices to physical time \(-1\) by the corresponding parabolic length and align the tested axes by rotations. The rescaled problems are all defined on \((-2,0)\) and retain the growth lower bound associated with finite-time blow-up. The preceding compactness and forward uniqueness argument then yields the same axisymmetric contradiction on \((-1,0)\). Local \(L^p\) distance for any \(1\le p<\infty\) also works, since the rescaled velocities have uniform local derivatives and compact convergence. A proof that arbitrarily late slices approach axisymmetry would therefore give regularity in this pointwise Type I class. [Axisymmetric regularity theorem](https://arxiv.org/pdf/0709.3599)

### A quantitative gap for rotating profiles from the mean circulation equation

The rotation average gives an explicit estimate of the mean flow in terms of the nonaxisymmetric part. Work at viscosity one in similarity variables and fix bounds \(|\nabla^j U(s,y)|\le D_j(1+|y|)^{-1-j}\) for \(0\le j\le4\). For an ancient Type I profile, the interior rescaling in Pineau–Vicol supplies the derivative bounds in terms of \(D_0\), independent of the period and rotation. [Pineau–Vicol, equation (7.2)](https://arxiv.org/html/2607.09619v2#S7.SS1)

Let \(V=\mathcal A U\), \(w=U-V\), and \(\varepsilon=\|w\|_{L^\infty_{s,y}}\). The mean \(V\) satisfies the axisymmetric similarity equation with force \(f=-\mathcal A((w\cdot\nabla)w)\). The mean and its forcing are periodic in phase, including for a profile periodic up to a rotation about the axis. In cylindrical variables \((r,z)\), put \(\Gamma=rV_\phi\) and \(\xi=(\operatorname{curl}V)_\phi/r\). Taking the azimuthal momentum and vorticity equations gives

\[
\begin{aligned}
(\partial_s-L_\Gamma)\Gamma&=r f_\phi,\qquad
L_\Gamma=\partial_r^2+\partial_z^2-(r^{-1}+r/2+V_r)\partial_r-(z/2+V_z)\partial_z,\\
(\partial_s-L_\xi+3/2)\xi&=\frac{\partial_z(\Gamma^2)}{r^4}+\frac{(\operatorname{curl} f)_\phi}{r},\qquad
L_\xi=\partial_r^2+\frac3r\partial_r+\partial_z^2-(r/2+V_r)\partial_r-(z/2+V_z)\partial_z.
\end{aligned}
\]

The vorticity equation uses the cancellation of the radial stretching term against differentiation of \((\operatorname{curl}V)_\phi=r\xi\). Similarity drift leaves no zeroth-order term for \(\Gamma\) and gives \(3/2\) for \(\xi\).

Set \(q(r)=\min(r^2,1)\), \(p(r)=r^{-1}(1+r)^{D_0}e^{-r^2/4}\), and define \(h(0)=0\) by

\[
h'(r)=\frac{\int_r^\infty p(v)q(v)\,dv}{p(r)}.
\]

Then \(h'\ge0\), and \(L_\Gamma h\le -q(r)\) follows from \((ph')'=-pq\) and \(V_r\ge-D_0/(1+r)\). At the axis \(h=O(r^2)\) because \(pq\) is integrable there. As \(r\to\infty\), the integral divided by \(p(r)\) is asymptotic to \(2/r\), by differentiation of numerator and \(p(r)/r\). Thus \(h\) grows logarithmically and \(\sup h/r\) and \(\sup h/r^2\) are finite. If \(|r f_\phi|\le M q(r)\), apply the maximum principle to \(\pm\Gamma-(M+\delta)h\) with \(\delta>0\). A positive maximum must occur at an interior point of the phase circle and the half-plane. At \(r=0\) the circulation vanishes uniformly. At \(r\to\infty\) the logarithmic barrier dominates the bounded circulation, and at \(|z|\to\infty\) with bounded \(r\) the circulation tends to zero. The strict differential inequality at a positive maximum is impossible. Letting \(\delta\downarrow0\) gives \(|\Gamma|\le Mh\), including a uniform estimate on \(|V_\phi/r|\).

For \(0<\varepsilon\le1\), spatial finite differences and the bound on fourth derivatives give \(\|\nabla^j w\|_\infty\le C_{D,j}\varepsilon^{1-j/4}\) for \(j=1,2,3\), with constants depending only on the derivative bounds. One obtains constants by interpolating a Taylor polynomial on four equally spaced points on a line, bounding the order-four remainder, and choosing spacing proportional to \(\varepsilon^{1/4}\). Polarization bounds mixed derivatives. The product rule gives \(\|\nabla f\|_\infty\le C_D\varepsilon^{3/2}\) and \(\|\nabla^2 f\|_\infty\le C_D\varepsilon^{5/4}\). For \(r\le1\), smooth axisymmetry gives \(|f_\phi|\le r\|\nabla f\|_\infty\). For \(r\ge1\), use both the derivative interpolation and the spatial decay to bound \(|r f_\phi|\) by \(\varepsilon\min(C_D r\varepsilon^{3/4},2D_1/r)\), which is at most \(C_D\varepsilon^{11/8}\). Thus \(M\le C_D\varepsilon^{11/8}\).

The right side in the \(\xi\) equation has sup norm at most \(C_D\varepsilon^{5/4}\). For the swirl term, use \(|\partial_z\Gamma|/r^2\le D_2\), obtained by differentiating the smooth swirl field and using its vanishing on the axis, together with \(|\Gamma|/r^2\le M\sup h/r^2\). The curl of the force has azimuthal component vanishing on the axis, so its quotient by \(r\) is bounded by a constant times \(\|\nabla^2 f\|_\infty\). The operator \(L_\xi\) lifts to a smooth uniformly elliptic diffusion in \(\mathbb R^5\), using \(r\) as the radius in four coordinates. The decay assumptions give \(\xi\to0\) uniformly at infinity, including at bounded \(r\) by the decay of second derivatives. The positive zeroth-order term and periodic maximum principle therefore give \(\|\xi\|_\infty\le (2/3)C_D\varepsilon^{5/4}\).

Consequently the azimuthal vorticity is bounded by the smaller of \(C_Dr\varepsilon^{5/4}\) and \(C_D(1+|y|)^{-2}\), giving sup norm at most \(C_D\varepsilon^{5/6}\). The swirl velocity itself has sup norm at most \(C_D\varepsilon^{11/8}\) by \(h/r\). The poloidal velocity is the symmetric part of \(V\) under reflection across a meridional plane, and its vorticity is precisely the azimuthal component. Biot–Savart at any output point bounds its sup norm by \(C_D(R\varepsilon^{5/6}+R^{-1})\) for \(R\ge1\). The inner bound integrates the inverse-square kernel on a ball. On the exterior, bound it by \(4(R+|x-y|)^{-2}\) and integrate against \((1+|y|)^{-2}\). This convolution is largest at \(x=0\) by layer cake of radial decreasing functions, and there its radial integral is at most \(16\pi/R\). The Biot–Savart representation uses the solution decaying at infinity, since the full convolution also decays and a decaying harmonic correction vanishes. Taking \(R=\varepsilon^{-5/12}\) and adding the swirl gives \(\|V\|_\infty\le C_D\varepsilon^{5/12}\).

For a nonzero exact profile the scaled Oseen integral gives \(\|U\|_\infty\ge c_*=1/(\pi K_1)\), where \(K_1\) is any bound on the unit-time projected heat derivative in \(L^1\). Indeed the kernel bound in the scaled integral has time factor \(e^{-v/2}(1-e^{-v})^{-1/2}\), whose integral is \(\pi\). Therefore \(\varepsilon\ge\min\{1,(c_* /(1+C_D))^{12/5}\}\). The case \(\varepsilon=0\) gives \(\Gamma=\xi=0\) directly and hence \(U=0\). For a rigidly rotating profile, the spatial sup and the Gaussian norm of \(w\) are phase-invariant. If \(\varepsilon_*\) is the displayed lower bound, there is a point with \(|w|\ge\varepsilon_*/2\) in \(B_R\) for \(R=\max(2,4D_0/\varepsilon_*)\). On its ball of radius \(\delta=\min(1,\varepsilon_* /(8(1+D_1)))\), the Lipschitz bound gives \(|w|\ge\varepsilon_*/4\). Thus the Gaussian velocity norm with weight \(e^{-|y|^2/8}\) has lower bound \((\varepsilon_*/4)(4\pi\delta^3/3)^{1/2}e^{-(R+\delta)^2/16}\). This yields a computable core threshold once the envelope and derivative bounds are fixed. [Scaled Oseen formula](WeightedVelocityCertificate.md#a-pointwise-certificate-without-truncating-the-velocity)

### Solving the steady azimuthal equation exactly

For a rigidly rotating profile, fix the poloidal part \(V_r,V_z\) of the axisymmetric mean and the entire nonaxisymmetric part \(w\). In the mean azimuthal equation the only unknown is \(\Gamma=rV_\phi\). The cross terms between the axisymmetric and nonaxisymmetric parts average to zero. The equation is linear in \(\Gamma\) and is independent of pressure:

\[
-L_\Gamma\Gamma=g,\qquad
g=-r\,[\mathcal A((w\cdot\nabla)w)]_\phi .
\]

Assume the prescribed fields are smooth, \(|V_r|+|V_z|\le D/(1+\sqrt{r^2+z^2})\), and \(w,\nabla w\) decay at least as \((1+|y|)^{-1}\) and \((1+|y|)^{-2}\), respectively. Bounded second derivatives of \(w\) also give \(|g|\le G q(r)\), with \(q(r)=\min(r^2,(1+r)^{-2})\) after increasing \(G\). Near the axis this uses the linear vanishing of the azimuthal component of a smooth axisymmetric force. Away from the axis it uses \(r|w||\nabla w|\lesssim(1+r)^{-2}\).

Use the earlier integrating factor \(p(r)\) with \(D_0=D\), and define \(h(0)=0\) and \(h'=p^{-1}\int_r^\infty p(v)q(v)\,dv\) with this new \(q\). Then \(L_\Gamma h\le-q\), and \(h=O(r^2)\) near zero. At infinity \(h'=O(r^{-3})\), since \(p'/p\le-r/4\) for sufficiently large \(r\) and \(\int_r^\infty p(v)\,dv\le4p(r)/r\) there. Thus \(h\) is bounded.

Solve the uniformly elliptic Dirichlet problems with zero boundary values on increasing bounded domains contained in \(r>0\) and exhausting that half-plane. The maximum principle yields \(|\Gamma|\le Gh\) for every bounded-domain solution. Interior elliptic estimates give a subsequential smooth limit on compact subsets of \(r>0\). It solves the equation, is bounded, and tends to zero at the axis by the same estimate. To show uniqueness in the class of bounded solutions continuous up to the axis with value zero, put

\[
\psi=1+r^2+z^2+(3+2D)h_0(r),
\]

where \(h_0\) is the same barrier integral with source one. Since \(L_\Gamma(r^2+z^2)\le 2+2D-r^2-z^2\), one has \(L_\Gamma\psi\le-(1+r^2+z^2)\). If \(B\) is a difference of two bounded solutions, \(\pm B-\delta\psi\) cannot have a positive maximum away from the axis and tends to a negative limit or to minus infinity on its other boundaries. Letting \(\delta\) tend to zero gives \(B=0\).

The solution defines a smooth physical swirl across the axis. Indeed \(\beta=\Gamma/r^2\) is bounded and satisfies the lifted elliptic equation in four radial coordinates and one axial coordinate

\[
-\left(\partial_r^2+\frac3r\partial_r+\partial_z^2-(r/2+V_r)\partial_r
  -(z/2+V_z)\partial_z\right)\beta +(1+2V_r/r)\beta=g/r^2 .
\]

The coefficients and \(g/r^2\) extend smoothly across the axis by axisymmetry. A radial cutoff removing a tube of radius \(\varepsilon\) allows passing to the full distributional equation. Its largest new derivative costs order \(\varepsilon^{-2}\) on a tube of volume order \(\varepsilon^4\) in any compact axial range, and \(\beta\) is bounded. Interior elliptic regularity makes \(\beta\) smooth there. The swirl vector in three dimensions is then \(\beta(r,z)(-x_2,x_1,0)\).

An angular barrier gives the full spatial velocity envelope. Write \(r=\rho\sin\vartheta\), \(z=\rho\cos\vartheta\). For an angular function alone,

\[
\rho^2 L_\Gamma H
=H''-(\cot\vartheta+\rho V_\vartheta)H'.
\]

On \(0<\vartheta\le\pi/2\), put \(p_\vartheta=(\sin\vartheta)^{-1}e^{D\vartheta}\) and \(H'=p_\vartheta^{-1}\int_\vartheta^{\pi/2}p_\vartheta\), with \(H(0)=0\). Reflect the result across \(\pi/2\). The derivative is zero at the joining point, the second derivatives match, and \(\rho^2L_\Gamma H\le-1\) by \(|\rho V_\vartheta|\le D\). Near either tip \(H\) is of order \(\sin^2\vartheta(1+|\log\sin\vartheta|)\), so \(c_D\sin^2\vartheta\le H\le C_D\sin\vartheta\) for positive constants. On the exterior \(\rho\ge1\), the prescribed force has \(|g|\lesssim\rho^{-2}\), and the existing estimate \(Gh(r)\) on \(\rho=1\) is bounded by a multiple of \(H\). Comparison with \(H\) and the growing \(\delta\psi\) on that exterior gives \(|\Gamma|\le C H(\vartheta)\), hence \(|V_\phi|\le C/\rho\).

For an approximate swirl \(\Gamma_a\) that is bounded and vanishes at the axis, a pointwise certificate \(|-L_\Gamma\Gamma_a-g|\le E q(r)\) gives the sharper comparison \(|\Gamma_a-\Gamma|\le E h(r)\) by the same barriers. If the residual is bounded by \(E\min(r^2,(1+\rho)^{-2})\), the angular comparison applied to the difference gives
\(\sup_{r,z}(1+\rho)|\Gamma_a-\Gamma|/r\le C_D E\).
This removes the steady azimuthal equation for fixed poloidal mean and waves and controls the velocity change in the Type I norm. The selected swirl must still enter the other momentum equations and their far-field constraints.

### A fixed point for the whole steady mean

The azimuthal inverse can be combined with the azimuthal vorticity equation. Fix a smooth nonaxisymmetric \(w\) and a candidate poloidal mean \(V_{\rm pol}\), with derivative bounds through orders three and two respectively of the form \(|\nabla^j v|\lesssim(1+|y|)^{-1-j}\). Form \(f=-\mathcal A((w\cdot\nabla)w)\), and obtain the unique circulation \(\Gamma\) from the preceding inverse, using \(V_{\rm pol}\) in its drift.

These stronger derivative assumptions yield \(|g|\lesssim r^2/(1+\rho)^4\), with \(\rho=\sqrt{r^2+z^2}\). Near the axis this follows by integrating the radial derivative of \(f_\phi\) at fixed \(z\). Away from the axis it follows from the decay of \(f\). In the angular barrier one may therefore replace the source one by \(\sin^2\vartheta\). The resulting \(H\) has order \(\sin^2\vartheta\) at both tips because \(p_\vartheta\sin^2\vartheta\) is integrable there. The comparison gives \(\beta=\Gamma/r^2=O((1+\rho)^{-2})\).

In the lifted equation for \(\beta\), spatial interior estimates on balls of radius \((1+\rho)^{-1}\) give \(|\nabla\beta|=O((1+\rho)^{-1})\). On these balls the rescaled drift is bounded and the source \(g/r^2\) is \(O((1+\rho)^{-4})\). Differentiate the lifted equation in \(z\). The zeroth-order coefficient becomes \(3/2+2V_r/r\). The new right side is \(O((1+\rho)^{-3})\), since the derivatives of the drift from \(V_{\rm pol}\) are \(O((1+\rho)^{-2})\), \(\partial_z(V_r/r)=O((1+\rho)^{-3})\), and \(\partial_z(g/r^2)=O((1+\rho)^{-5})\). In each quotient the estimates near the axis follow by radial integration before division. On a sufficiently distant exterior region the zeroth-order coefficient is positive and a positive multiple of \(\rho^{-2}\) is a supersolution. Comparison gives \(\partial_z\beta=O((1+\rho)^{-2})\).

Now solve

\[
(-L_\xi+3/2)\xi
=2\beta\,\partial_z\beta+\frac{(\operatorname{curl}f)_\phi}{r}
\]

in the lifted five-dimensional space. The source is smooth and \(O((1+\rho)^{-4})\). The curl quotient even decays as \((1+\rho)^{-5}\), using the same axis integration. The positive reaction gives a bounded solution by zero-boundary exhaustion and uniform maximum estimates. A growing comparison function \(C+\rho^2\) proves uniqueness among bounded solutions. On a sufficiently distant exterior, \(\rho^{-3}-\rho^{-4}\) is a positive supersolution with \((-L_\xi+3/2)(\rho^{-3}-\rho^{-4})\ge c\rho^{-4}\). The leading dilation and reaction cancel on the degree-\(-3\) term. The negative degree-\(-4\) correction contributes \(\rho^{-4}/2\), and the other terms decay faster. Comparing, with an arbitrarily small growing barrier to handle infinity, gives \(\xi=O((1+\rho)^{-3})\).

Finally reconstruct a poloidal mean from the smooth azimuthal vorticity \(r\xi e_\phi\) by Biot–Savart. The convolution of the inverse-square kernel with \((1+|y|)^{-2}\) is bounded by \(C/(1+|y|)\), so the output has the same velocity envelope. At a fixed point \(V_{\rm pol}\) of this construction, the mean momentum residual has zero azimuthal component and zero azimuthal curl. The residual is a gradient because it is smooth and axisymmetric on all of \(\mathbb R^3\). Thus a fixed point solves the entire projected mean equation for the prescribed waves. The remaining tasks are to validate such a fixed point in the needed norms and to solve the nonaxisymmetric momentum equations.

When \(w=0\), the two bounded elliptic inverses give \(\Gamma=0\) and then \(\xi=0\) for every input drift. The fixed-point formulation therefore recovers the zero mean in the axisymmetric case within these envelopes.

### A finite comparison time without periodicity

The mean circulation estimate also applies to a general rescaled solution on finite or infinite intervals in \(s\) under the same decay and derivative bounds. Use the same \(p\), and form \(h_0\) using the integral with \(q=1\). It has \(L_\Gamma h_0\le-1\) and \(h_0=O(r^2(1+|\log r|))\) near the axis. Set \(\psi=1+r^2+(2D_0+1)h_0\). The drift bound gives \(L_\Gamma r^2\le-r^2+2D_0\), hence \(L_\Gamma\psi\le-(1+r^2)\le-\mu\psi\), with \(\mu=(\sup_r\psi/(1+r^2))^{-1}>0\). With \(|r f_\phi|\le Mq\) throughout \([s_0,s_1]\), comparison on that interval gives

\[
|\Gamma(s,r,z)|\le M h(r)+D_0e^{-\mu(s-s_0)}\psi(r).
\]

The second term dominates the initial circulation, and its growth at large \(r\) makes comparison on truncated domains valid for every finite interval. For \(r\ge\eta>0\), division by \(r^2\) gives an error from the second term bounded by a constant depending on \(\eta\) times \(e^{-\mu(s-s_0)}\). For \(r<\eta\), the quotient \(V_\phi/r\) differs from its value at \(\eta\) along the ray by at most \(D_2\eta\), using its integral representation in terms of \(\partial_r V_\phi\). Taking \(\eta\) small and waiting a finite comparison time yields the same bound on \(\|\Gamma/r^2\|_\infty\) as in the periodic argument, with an arbitrarily small additive error. The same argument for \(V_\phi\) uses \(h/r\) on \(r\ge\eta\) and \(|V_\phi|\le D_1\eta\) in the remaining region.

If \(\|w(s)\|_\infty\le\varepsilon\) during a sufficiently long interval, the force bound above gives \(M\le C_D\varepsilon^{11/8}\). After the circulation comparison time, the right side of the \(\xi\) equation is at most \(C_D\varepsilon^{5/4}\) plus an arbitrarily small error. Parabolic comparison with the positive zeroth-order term \(3/2\) removes the initial \(\xi\) bound exponentially. Biot–Savart then gives \(\|U(s)\|_\infty\le(1+C_D)\varepsilon^{5/12}\) plus a small error at a sufficiently late time in that interval. For a solution singular at the physical terminal time, the local lifespan bound supplies a universal positive lower bound on \(\|U(s)\|_\infty\) at every earlier rescaled time. This rules out arbitrarily long intervals of small nonaxisymmetry at fixed derivative bounds, with explicit choices of threshold and comparison time. [Lifespan lower bound used in the fixed-ball argument](#a-uniform-gap-from-axisymmetry)

### A quantitative test on one rescaled time slice

The finite-time comparison also gives a threshold on a single time slice whenever the Type I envelope and derivative bounds hold from that slice to the terminal time. Normalize the possible singularity to physical time zero, use \(\tau=-t\) and \(s=-\log\tau\), and write \(U(s,y)=\sqrt\tau\,u(t,\sqrt\tau\,y)\). Fix an axis and put \(w_{\rm phys}=(I-\mathcal A)u\). The heat operator and the projected stress operator commute with \(\mathcal A\). With \(v_{\rm phys}=\mathcal A u\), the tensor \(v_{\rm phys}\otimes v_{\rm phys}\) is invariant under the action of the rotation group on tensors. Thus the stress in the mild equation for \(w_{\rm phys}\) satisfies

\[
\|(I-\mathcal A)(u\otimes u)\|_\infty
\le 2\|u\otimes u-v_{\rm phys}\otimes v_{\rm phys}\|_\infty
\le 4\|u\|_\infty\|w_{\rm phys}\|_\infty.
\]

From a slice with \(\tau=\tau_0\), a similarity time increment \(\delta\) corresponds to a physical interval of length \(\tau_0(1-e^{-\delta})\). On that interval \(\|u\|_\infty\le D_0e^{\delta/2}/\sqrt{\tau_0}\). Use the heat sup-norm contraction and the bound \(K_1/\sqrt{t}\) for the \(L^1\) norm of the derivative of the projected heat kernel. If \(M\) is the supremum of \(\|w_{\rm phys}\|_\infty\) over the interval, the mild equation gives

\[
M\le \|w_{\rm phys}(t_0)\|_\infty+8K_1D_0\sqrt{e^\delta-1}\,M.
\]

For \(D_0>0\), take \(\delta=\log(1+(16K_1D_0)^{-2})\). Since \(\sqrt{\tau}\le\sqrt{\tau_0}\), the rescaled nonaxisymmetric norm grows by at most a factor two on each such interval, relative to its value on the initial slice. A Type I solution with \(D_0=0\) is identically zero.

Let \(\varepsilon>0\) and \(L<\infty\) be the threshold and comparison time from the preceding argument, chosen so that having \(\|U-\mathcal A U\|_\infty\le\varepsilon\) for an interval of length \(L\) contradicts the universal lifespan lower bound at the end of that interval. Then set \(b=\varepsilon 2^{-\lceil L/\delta\rceil}\). If one rescaled slice satisfies \(\|U-\mathcal A U\|_\infty\le b\), the short-interval mild estimate yields the requisite bound throughout the next \(L\) similarity time units. A singular solution therefore has \(\|U-\mathcal A U\|_\infty>b\) at every such slice. The constants are independent of the tested axis, which is held fixed only during the comparison interval.

In particular, put \(R=\max(1,4D_0/b)\) and \(\rho=\min(1,b/(8(1+D_1)))\). The exterior envelope bounds \(|U-\mathcal A U|\) by \(b/2\) outside \(B_R\). In a singular solution there is a point in \(B_R\) at which \(|U-\mathcal A U|>b\), and the gradient bound \(2D_1\) gives \(|U-\mathcal A U|>b/2\) on its ball of radius \(\rho\). Thus the Gaussian velocity norm at every such slice is bounded below by

\[
\frac b2\left(\frac{4\pi\rho^3}{3}\right)^{1/2}e^{-(R+\rho)^2/16}.
\]

This is a single-time regularity test in the pointwise Type I class. It needs no periodicity or rigidity of the rotating core. [Finite comparison time](#a-finite-comparison-time-without-periodicity)

### Sustained pressure variation at a Type I singularity

Work in the similarity frame with a fixed spatial orientation, at viscosity one. Assume that a smooth whole-space mild solution on \(t_0<t<0\) is singular at zero and, in similarity variables, satisfies

\[
|U(s,y)|\le \frac{D}{1+|y|},\qquad |\Omega(s,y)|\le K,
\qquad \Omega=\nabla\times U.
\]

Use a smooth pressure \(P\) in the centered gauge from the quadratic stress, with \(\|P\|_\infty\) finite by the pressure bound above when the spatial derivative envelope holds. There is a computable \(\gamma>0\), depending only on \(D,K\) and the universal mild lifespan constant, such that every interval \([s_0,s_1]\) of length \(L\ge1\) obeys

\[
\int_{s_0}^{s_1}\|(\partial_s P(s))_+\|_{\infty}\,ds
\ \ge\ \gamma(L-1)-2\left\|P+\tfrac12|U|^2+\tfrac12 y\cdot U\right\|_\infty .
\tag{1}
\]

For a bound using a fixed ball, suppose also \(\|\partial_sP\|_\infty\le B\) over the same similarity interval. Choose \(R_P>0\) with \(B(12+4D^2)/R_P^2\le\gamma/2\). Then the estimate holds with the norm on \(B_{R_P}\) on the left and an additional subtraction of \(\gamma L/2\) on the right. In particular, sufficiently quiet pressure on arbitrarily long comparison intervals excludes a singularity under these envelope hypotheses.

To obtain the lower bound, the lifespan estimate first gives \(\|U(s)\|_\infty\ge c>0\) for a universal \(c\) at every slice. Choose \(R_1=\max(1,4D/c)\) and a point \(y_*\in B_{R_1}\) where \(|U|\ge c/2\). Take a cutoff \(\chi_R\) equal to one on \(B_R\), zero off \(B_{2R}\), with \(|\nabla\chi_R|\le2/R\). Write \(N=(-\Delta)^{-1}\), \(V=\chi_R U\), and use the identity \(V=\operatorname{curl}N\operatorname{curl}V-\nabla N\operatorname{div}V\). At \(y_*\), this represents \(U\) as \(\operatorname{curl}N(\chi_R\Omega)\) plus two cutoff terms with sources \(\nabla\chi_R\times U\) and \(\nabla\chi_R\cdot U\). If \(R\ge2R_1\), their total magnitude is at most \(40D/R\). Indeed both source norms are at most \(2D/R^2\) on the annulus, where the kernel is at most \(1/(\pi R^2)\), and the annulus has volume \(28\pi R^3/3\).

For the remaining Biot–Savart integral, the contribution from \(|z-y_*|<h\) is at most \(Kh\), by the bound \(1/(4\pi|z-y_*|^2)\) on the kernel. Take \(h=\min(1,c/(8K))\) and \(R\ge\max(2R_1,320D/c)\). For \(K=0\) the field is harmonic and decays, so the singular case has \(K>0\). Both error contributions are at most \(c/8\). Cauchy–Schwarz bounds the kernel outside \(B_h(y_*)\) by \((4\pi h)^{-1/2}\) in \(L^2\), so

\[
\int_{B_{2R}}|\Omega(s,y)|^2\,dy\ge q,\qquad q=(c/4)^2\,4\pi h .
\tag{2}
\]

The estimate holds at every \(s\) and does not use a similarity period.

Write \(\Pi=P+\tfrac12|U|^2+\tfrac12 y\cdot U\). Adding \(\partial_s\Pi\) to the fixed-orientation Bernoulli identity gives

\[
(\partial_s-\Delta+(y/2+U)\cdot\nabla)\Pi=\partial_sP-|\Omega|^2.
\tag{3}
\]

The only time derivative on the right is that of pressure. For the identity before this rearrangement see [Pineau and Vicol, equation (7.7)](https://arxiv.org/html/2607.09619v2#S7.SS3).

Starting at the origin at time \(s_1\), run the diffusion \(X_r\) for \(0\le r\le L\) with covariance \(2I\) and drift \(-X_r/2-U(s_1-r,X_r)\). Its time parameter \(r\) increases toward earlier similarity times. When \(\partial_sP\) is bounded, Itô's formula for (3), stopped on balls and then passed to the full space, yields

\[
\mathbb E\Pi(s_0,X_L)-\Pi(s_1,0)
=\int_0^L\mathbb E\bigl[|\Omega|^2-\partial_sP\bigr](s_1-r,X_r)\,dr.
\tag{4}
\]

For the general lower bound, replace \(\partial_sP\) by its positive part in the stopped formula. If its time integral of sup norms is finite, boundedness of \(\Pi\), \(\Omega\), and the integrable lower bound on the source justify passing to the limit in this one-sided version. Itô's formula and \(2D|X|\le |X|^2/2+2D^2\) give \(\mathbb E|X_r|^2\le C_0=12+4D^2\) uniformly in \(r\).

For \(r\ge1\), condition on \(X_{r-1}\). With probability at least \(1/2\) this point lies in \(B_{\sqrt{2C_0}}\). Starting from such a point, the unit-time Ornstein–Uhlenbeck transition with drift \(-y/2\) has an explicit density bounded below on \(B_{2R}\) by

\[
d=\bigl(4\pi(1-e^{-1})\bigr)^{-3/2}
\exp\!\left(-\frac{(2R+e^{-1/2}\sqrt{2C_0})^2}{4(1-e^{-1})}\right)>0.
\]

Let \(f(y)=|\Omega(s_1-r,y)|^2\mathbf 1_{B_{2R}}(y)\), so \(0\le f\le K^2\) and its Ornstein–Uhlenbeck expectation is at least \(dq\) by (2). Girsanov's density \(Z\) for the bounded drift perturbation \(-U\) satisfies \(\mathbb E_{\mathrm{OU}}Z^{-1}\le e^{D^2/2}\) on a unit interval. Indeed the stochastic-exponential integrand has magnitude at most \(D/\sqrt2\), and the inverse density is its opposite exponential martingale multiplied by the exponential of its quadratic variation. Weighted Cauchy–Schwarz gives

\[
\mathbb E_{\mathrm{OU}}(Zf)\ \ge\
\frac{(\mathbb E_{\mathrm{OU}}f)^2}{K^2 e^{D^2/2}}.
\]

It follows that \(\mathbb E|\Omega(s_1-r,X_r)|^2\ge\gamma=(dq)^2/(2K^2e^{D^2/2})\) for every \(r\ge1\). Inserting this into (4) proves (1). For the ball version, use
\(\mathbb E(\partial_sP)_+(s_1-r,X_r)\le\|(\partial_sP)_+(s_1-r)\|_{L^\infty(B_{R_P})}+BC_0/R_P^2\)
for \(0\le r\le L\). For an exact rigidly rotating nonzero profile the normalized pressure rotates with the same angular speed, so the bound tests the angular variation of its pressure. For a general possible Type I singularity it tests variation over similarity time. The estimate requires the pressure generated by the actual solution.

### Pressure approaching a fixed shape

The same diffusion also tests the amplitude of pressure variation. Fix a smooth spatial pressure \(P_*\), put \(Q(s)=P(s)-P_*\), and denote \(\Delta-(y/2+U)\cdot\nabla\) by \(\mathcal G_s\). Since \(\partial_sP=\partial_sQ\), equation (3) gives an identity for \(\Pi-Q\) with source \(\mathcal G_s Q-|\Omega|^2\). Repeating the stopped Itô argument gives

\[
\gamma(L-1)\le 2(\|\Pi\|_\infty+\|Q\|_\infty)
    +\int_{s_0}^{s_1}\|\mathcal G_s Q(s)\|_\infty\,ds.
\tag{5}
\]

In particular the estimate uses no uniform bound on the time derivative of \(Q\). Taking \(P_*=P(s_0)\) makes the smallness condition test the pressure excursion from the initial pressure on that comparison interval.

Use the bounds \(|P(s,y)|\le D_P(1+|y|)^{-1}\), \(|\nabla P(s,y)|\le D_P(1+|y|)^{-3/2}\), and \(\|\nabla^3P\|_\infty\le D_P\). If \(\sup_{s\in[s_0,s_1]}\|Q(s)\|_\infty\le\varepsilon\le1\), finite differences with spacing proportional to \(\varepsilon^{1/3}\) give \(\|\nabla Q\|_\infty\le C\varepsilon^{2/3}\) and \(\|\nabla^2Q\|_\infty\le C\varepsilon^{1/3}\). The first estimate uses a centered difference with a third-derivative remainder, and the second uses a second difference with that same derivative bound. For the unbounded drift coefficient, combine the first estimate with spatial decay to get

\[
|y\cdot\nabla Q|\le C\min\{|y|\varepsilon^{2/3},(1+|y|)^{-1/2}\}
\le C\varepsilon^{2/9}.
\]

Thus \(\sup_s\|\mathcal G_s Q\|_\infty\le C(D,D_P)\varepsilon^{2/9}\). First choose \(\varepsilon\) so this is at most \(\gamma/2\), and then choose \(L>2+4(\|\Pi\|_\infty+1)/\gamma\). Estimate (5) contradicts a pressure excursion of at most \(\varepsilon\) on any such interval of a singular solution. In particular a rescaled pressure that is Cauchy in the uniform spatial norm at late similarity times precludes a terminal singularity in this class.

Distributional convergence of the centered rescaled pressure as \(s\to\infty\) also suffices under these envelopes. The first derivative bound gives equicontinuity on balls, and the zeroth-order envelope bounds the uniform tail. The pressure slices are therefore relatively compact in the uniform norm. If they converge distributionally, every uniformly convergent subsequence has the same limit, giving uniform convergence.

For a solution with the pointwise Type I velocity bound, the weaker pressure bounds used here can be obtained using only a fixed rescaled interior radius at sufficiently late similarity times. In physical variables, apply the spatial interior derivative estimates on backward cylinders of radius \(\sqrt{-t}/4\) centered at \((y\sqrt{-t},t)\). They stay in the time domain for \(t\) sufficiently close to zero and give uniform bounds for \(\nabla^j U\) for \(1\le j\le4\) at all \(y\). This includes the bound on \(\Omega\) in (2). Using fourth-order finite differences in a ball of fixed radius about \(y\) and the decaying velocity there gives \(|\nabla U(y)|\lesssim(1+|y|)^{-3/4}\) and \(|\nabla^2U(y)|\lesssim(1+|y|)^{-1/2}\). In particular \(T=U\otimes U\) obeys \(|T|\lesssim(1+|y|)^{-2}\) and \(|\nabla^2 T|\lesssim(1+|y|)^{-3/2}\). [Interior velocity estimates](https://arxiv.org/html/2607.09619v2#S7.SS1)

For the centered pressure \(R_iR_jT_{ij}\), split its kernel at unit distance from the output point. For \(\nabla P\), subtract \(\nabla T(y)\) in the local principal value to obtain \(O((1+|y|)^{-3/2})\) from the second derivative of \(T\). In the exterior part integrate by parts to place the derivative on the kernel, which then decays as inverse distance to the fourth power. Its convolution over that part with \((1+|y|)^{-2}\), including the unit-sphere boundary term, is \(O((1+|y|)^{-2})\). For \(P\) itself, the intermediate annulus from unit distance to \(|y|/2\) contributes at most \(O((1+|y|)^{-2}\log(2+|y|))\), and the local and far integrals satisfy the weaker claimed decay. Finally the unit-ball subtraction and exterior integration by parts for three derivatives give a uniform bound from four bounded derivatives of \(T\). This avoids needing any backward cylinders of radius comparable to \(|y|\sqrt{-t}\).

The same estimates give a finite \(B\) for the ball version of (1). The similarity equation and its first spatial derivative bound \(|U_s|\lesssim(1+|y|)^{1/4}\) and \(|\nabla U_s|\lesssim(1+|y|)^{1/2}\). The powers come from \(y\cdot\nabla U\) and \(y\cdot\nabla^2 U\), respectively. Thus \(|\partial_sT|\lesssim(1+|y|)^{-3/4}\) and \(|\nabla\partial_s T|\lesssim(1+|y|)^{-1/2}\). The unit-ball subtraction for \(R_iR_j(\partial_sT_{ij})\) is uniformly bounded. The intermediate annulus contributes \(O((1+|y|)^{-3/4}\log(2+|y|))\), and the far integral is \(O((1+|y|)^{-3/4})\). These estimates justify differentiating the centered pressure in the kernel formula and bound \(\partial_sP\) in the uniform spatial norm.

The excursion criterion can also use a finite set of spatial pressure averages. Choose a ball outside which \(|P|\le\varepsilon/8\), and cover it by finitely many balls of radius at most \(\varepsilon/(8D_P)\). If each ball average changes by at most \(\varepsilon/2\) from its initial value throughout the comparison interval, the gradient bound gives \(\|Q(s)\|_\infty\le\varepsilon\). Therefore a singularity requires a detectable change in at least one such average on each sufficiently long interval. Each average can equally be written as a pairing of the velocity stress with the double Riesz transform of that ball's normalized indicator.

#### A local pressure criterion

Suppose \((u,p)\) is smooth on \(B_1\times[-1,0)\), satisfies \(|u(x,t)|\le D/(\sqrt{-t}+|x|)\), and has \(p\) uniformly bounded on the annulus \(1/2<|x|<3/4\). If \(P(s,y)=e^{-s}p(e^{-s/2}y,-e^{-s})\) converges in distributions on every fixed similarity ball as \(s\to\infty\), then \((0,0)\) is regular. In fact the finite pressure averages above also detect an excursion at a singularity in this local setting. The annular bound fixes the gauge up to terms that vanish in similarity variables.

Suppose \((0,0)\) is singular. The contrapositive of Proposition 9.5 gives constants \(R_e,q_e>0\) such that \(\int_{B_{R_e}}|\Omega(s)|^2\ge q_e\) at every sufficiently late slice. Lemma 9.2 gives uniform local Type I bounds for spatial derivatives, so on \(|y|\le(3/4)e^{s/2}\) we have \(|\nabla_y^j U(s,y)|\le C_j(1+|y|)^{-1-j}\) for \(j\le4\), including a uniform vorticity bound \(K\). [Pineau and Vicol, Proposition 9.5 and Lemma 9.2](https://arxiv.org/html/2607.09619v2#S9)

Choose \(\chi=1\) on \(B_{2/3}\), supported in \(B_{3/4}\). At each time write \(p=p_{\rm loc}+h\) with \(p_{\rm loc}=R_iR_j(\chi u_i u_j)\). The difference \(h\) is harmonic on \(B_{2/3}\) by the pressure Poisson equation. On the sphere \(|x|=3/5\), \(p_{\rm loc}\) is uniformly bounded. In the local principal value use the uniform stress and first derivative bounds in a fixed neighborhood of that sphere, and in the remaining kernel integral use the uniform \(L^1\) norm of the cutoff stress, which follows by integrating the squared Type I envelope. The annular pressure bound, harmonic maximum principle and interior harmonic estimates give uniform bounds on \(h\) and its first three derivatives on \(B_{1/2}\).

After scaling, the localized pressure is the double Riesz transform of the stress \(\chi(e^{-s/2}y)U_iU_j\), extended by zero. A spatial derivative of the cutoff carries a factor \(e^{-s/2}\lesssim(1+|y|)^{-1}\) on its support. Thus the global spatial pressure estimates preceding this criterion apply to the localized pressure with constants independent of \(s\). The \(j\)-th derivatives of the scaled harmonic part are \(O(e^{-s(1+j/2)})\) on \(|y|\le e^{s/2}/2\). Together these give the same bounds for \(|P|\), \(|\nabla P|\), \(|\nabla^3P|\), and \(|\Pi|\) on that expanding interior domain.

Fix a comparison interval \([s_0,s_0+L]\) with \(s_0\) large. Take \(R_b=e^{s_0/2}/8\) and extend \(U\) to all space by a smooth cutoff equal to one on \(B_{2R_b}\), supported in \(B_{3R_b}\). The extended drift still obeys \(|U_{\rm ext}|\le D/(1+|y|)\). For the backward diffusion from the origin at \(s_0+L\), stop at the earlier of \(L\) and the first exit from \(B_{R_b}\). Denote this stopping time by \(\sigma\). Itô's formula applied to \(|X|^2\) up to \(\sigma\) bounds the exit probability by \((6+2D)L/R_b^2\), since the generator gives \(6-|X|^2-2X\cdot U_{\rm ext}\le6+2D\).

For the unstopped diffusion, the unit-time transition estimate used in (1) gives an expectation of at least \(\gamma>0\) for \(|\Omega(s_0+L-r,X_r)|^2\mathbf 1_{B_{R_e}}(X_r)\) at each \(1\le r\le L\). Here \(\gamma\) uses the fixed local lower bound \(q_e\), and \(B_{R_e}\subset B_{R_b}\) for large \(s_0\). Stopping removes at most \(K^2 L\) times the exit probability from the expected integral. Applying Itô's formula to \(\Pi-Q\) up to \(\sigma\), with \(Q(s)=P(s)-P(s_0)\), therefore gives

\[
\gamma(L-1)-K^2(6+2D)L^2/R_b^2
\le 2(\|\Pi\|_\infty+\|Q\|_\infty)
    +L\sup_{\substack{s_0\le s\le s_0+L\\ |y|\le R_b}}|\mathcal G_s Q(s,y)|.
\]

The sup norms on the right can be taken on the comparison cylinder with spatial ball \(B_{2R_b}\). Distributional convergence and the derivative bounds imply uniform Cauchy convergence on each fixed ball by compactness. The uniform decay \(|P|\lesssim(1+|y|)^{-1}\) then gives \(\|Q\|_\infty\le\varepsilon\) on \(B_{2R_b}\) for all sufficiently late \(s_0\). The finite differences used in (5) are available on \(B_{R_b}\) using values in \(B_{2R_b}\) and give \(\|\mathcal G_s Q\|_\infty\le C\varepsilon^{2/9}\) there. Choose \(L\) so \(\gamma(L-1)>2(\|\Pi\|_\infty+1)+\gamma L/2\), then \(\varepsilon\le1\) so \(C\varepsilon^{2/9}\le\gamma/4\), then \(s_0\) so the exit error is at most \(\gamma L/4\). This contradicts the last inequality. The finite-average version follows by using the same fixed cover and uniform tail as in (5) to bound \(Q\) on \(B_{2R_b}\).

For a smooth whole-space solution with uniformly bounded kinetic energy and the canonical pressure, the annular pressure bound follows from the local velocity hypothesis. Around each point in the annulus, split the double Riesz transform into its part at distance less than \(1/16\) and the remaining integral. The local velocity and first derivative bounds are uniform there by Lemma 9.2, applied with \(\varepsilon=1/8\) for times close to zero. The remaining kernel is bounded and the whole-space stress has uniformly bounded \(L^1\) norm by the kinetic energy. This supplies the annular bound at the times needed in the proof. [Local spatial estimates](https://arxiv.org/html/2607.09619v2#S9.SS1)

#### A whole-space criterion under the temporal Type I bound

Let \(u\) be the smooth whole-space evolution of finite-energy data up to a possible first blow-up time \(T\), continued as a Leray–Hopf solution. Assume only the temporal Type I envelope \(\|u(t)\|_\infty\le D/\sqrt{T-t}\). At a candidate singular point \(x_0\), use \(\tau=T-t\), \(s=-\log\tau\), \(U(s,y)=\sqrt{\tau}\,u(x_0+\sqrt{\tau}y,t)\), and the centered rescaled pressure

\[
P(s,y)=\tau[p(x_0+\sqrt{\tau}y,t)-p(x_0,t)] .
\]

If these \(P(s)\) converge distributionally on every fixed similarity ball, then \((x_0,T)\) is regular. In particular, no reciprocal-distance envelope on \(u\) is needed for this whole-space conclusion. Centering makes the hypothesis invariant under additions of a pressure depending only on time.

Suppose the point is singular. The temporal Type I bound gives the small-radius Morrey energy bound (14) in Barker and Prange. Their Theorem 2 then gives \(\|U(s)\|_{L^3(B_{R_1})}\ge c_1>0\) at a fixed radius \(R_1\) for every sufficiently late \(s\). The same Morrey bound gives \(\|U(s)\|_{L^2(B_{2R})}\le M\sqrt{2R}\) for any fixed \(R\ge1\) and all sufficiently late \(s\), by applying (14) at physical radius \(2R\sqrt\tau\). [Barker and Prange, Theorem 2 and equations (14)–(16)](https://arxiv.org/abs/1812.09115) · [Seregin and Zajączkowski, scale-invariant energy estimates](https://www.mathnet.ru/eng/znsl196)

Interior derivatives on unit-size backward similarity-scale cylinders give uniform bounds for \(\nabla^j U\) for \(j\le4\), including \(\|\Omega\|_\infty\le K\). The \(L^3\) concentration gives a fixed positive pointwise lower bound on \(|U|\) somewhere in \(B_{R_1}\) at every late slice. Use the cutoff Biot–Savart test of (2) at such a point with \(R\ge2R_1\). In the cutoff terms, Cauchy–Schwarz gives \(\int_{B_{2R}\setminus B_R}|U|\lesssim M R^2\) by the Morrey bound. The kernel and cutoff derivative give \(R^{-2}\) and \(R^{-1}\), respectively, so those errors are \(O(M/R)\). Fix \(R\) large and use the same near-field bound \(Kh\) and far-field Cauchy–Schwarz as in (2). This proves \(\int_{B_{2R}}|\Omega(s)|^2\ge q>0\) at each sufficiently late slice. [Interior derivative estimates](https://arxiv.org/html/2607.09619v2#S7.SS1)

For the canonical pressure, the uniform velocity derivative bounds give \(\|\nabla^j P(s)\|_\infty\le C_j\) for \(1\le j\le3\). In the differentiated double Riesz kernel formula, use a unit-ball principal value subtraction on \(\nabla^j(U_iU_j)\). In the exterior part integrate by parts to move the \(j\) derivatives to the kernel. The resulting kernel is integrable there for each \(j\ge1\), and the boundary terms use bounded stress derivatives. Since \(P(s,0)=0\), this gives \(|P(s,y)|\le C_1 |y|\).

Use the same diffusion \(X_r\) and the same unit-interval lower bound \(\mathbb E|\Omega(s_1-r,X_r)|^2\ge\gamma>0\) as in (1), now with the fixed ball from the Morrey argument. This calculation only uses \(\|U\|_\infty\le D\), the second moment bound \(C_0\), and the fixed vorticity concentration. With \(Q=P-P(s_0)\) the functions \(\Pi-Q\) and \(\mathcal G_sQ\) have at most linear growth in \(|y|\), uniformly in \(s_0\) and \(s\). The stopped formula passes to the full diffusion since its path supremum has a finite second moment on each finite time interval. The uniform bound on \(\mathbb E|X_r|^2\) gives a fixed endpoint constant \(C_2\) and hence

\[
\gamma(L-1)
\le C_2+\int_0^L\mathbb E|\mathcal G_{s_1-r}Q(s_1-r,X_r)|\,dr .
\]

Choose a fixed \(R_P\) large enough that the contribution from \(|X_r|>R_P\) is at most \(\gamma/4\) at each \(r\). This follows from the linear growth bound and the uniform second moment, which bound the tail expectation by \(C C_0(R_P^{-1}+R_P^{-2})\). Pressure convergence and local equicontinuity give a uniformly small excursion on \(B_{R_P+1}\) for all sufficiently late intervals. The finite differences of (5) then make \(|\mathcal G_sQ|\le\gamma/4\) on \(B_{R_P}\). For \(L>2+2C_2/\gamma\) sufficiently far in the future, the last inequality contradicts the lower bound. As in the pointwise Type I case, a fixed finite set of small-ball pressure averages suffices to detect the necessary pressure excursion.

#### The local quadratic source of pressure suffices

In the same temporal Type I class, it suffices that the scalar

\[
S_U(s,y)=\sum_{i,j}\partial_iU_j(s,y)\,\partial_jU_i(s,y)
\]

converges in spatial distributions on any one nonempty fixed similarity ball. This is a condition on the velocity derivatives alone. By the pressure Poisson equation, \(S_U=-\Delta P\).

First sharpen the growth bound for \(P\) to \(|P(s,y)|\le C(1+\log(2+|y|))\), uniformly in \(s\). In the double Riesz representation of the centered difference \(P(s,y)-P(s,0)\), estimate the unit-distance principal value at either output point by the uniform stress gradient. The nondelta kernel is \(O(|z|^{-3})\). Between unit distance and \(4(1+|y|)\) its absolute integral against bounded stress is \(O(1+\log(2+|y|))\). Outside a ball of that large radius centered at \(0\), the difference of kernels has size \(O(|y||z|^{-4})\), with uniformly bounded integral. The local terms from the stress values are bounded as well. This proves a uniform sublinear pressure envelope.

Take any two sequences of late similarity times admitting local limits of the centered pressures. After extracting further subsequences, the associated parabolically rescaled velocities converge with their spatial derivatives on compact negative-time cylinders as in the one-slice argument below, with the selected times at \(-1\). The two limiting sources are therefore the scalar quadratic expressions of two smooth unforced velocity slices. They are real analytic, since each limiting velocity is spatially analytic at that interior time. Convergence on the one given ball makes the limiting sources agree there. The identity theorem makes them agree on all of \(\mathbb R^3\). The two limiting pressures consequently differ by a harmonic function with logarithmic growth. That difference is constant by the harmonic interior gradient estimate on arbitrarily large balls, and vanishes at the origin by centering. Local equicontinuity and the uniform value bound give compactness of pressure sequences on each fixed ball. The uniqueness of their limits therefore gives the pressure convergence required by the temporal Type I criterion. [Spatial analyticity for unforced smooth slices](https://arxiv.org/html/2609.20803v2#S2.SS1)

The same argument applies to an increment at a fixed time shift \(a\), with or without a fixed rotation \(R\). If \(S_U(s+a,R^{-1}\cdot)-S_U(s,\cdot)\) tends to zero in distributions on one similarity ball, its two limiting analytic slices agree after rotation everywhere. The sublinear envelope and centering give the corresponding asymptotic pressure symmetry. Thus two incommensurate periods of this local scalar observable satisfy the pressure-period criterion below.

In fact finitely many velocity stress moments on any chosen similarity ball \(B_r\) suffice. Let \(\mathcal K\) be the closure of the late slices \((U(s),P(s))\) in \(C^1_{\rm loc}\times C_{\rm loc}\). The derivative bounds, centered pressure envelope, and the rescaled compactness argument make it compact. Every member has an analytic velocity slice, and two elements with the same scalar source on \(B_r\) have equal centered pressures by the preceding argument. Fix the pressure comparison ball \(B_{R_P+1}\) and the necessary excursion threshold \(\varepsilon\). The pairs of elements in \(\mathcal K^2\) with pressure separation at least \(\varepsilon\) on this ball form a compact set. For each pair there is a test \(\phi\in C_c^\infty(B_r)\) and a \(\delta>0\) such that the absolute difference of the two scalar source pairings exceeds \(\delta\). This strict bound holds in an open neighborhood of the pair. A finite subcover gives finitely many tests and one positive minimum threshold. Thus a singularity must exhibit a change exceeding that threshold in at least one of these moments on each sufficiently long late comparison interval. Each moment can be measured directly as

\[
\langle S_U,\phi\rangle=\sum_{i,j}\int U_iU_j\,\partial_i\partial_j\phi\,dy ,
\]

using incompressibility and two integrations by parts.

#### A quantitative continuation bound for the pressure source

Under temporal Type I, bounded-data analytic smoothing after a fixed rescaled elapsed time gives uniform constants \(\rho,M_0>0\) for the holomorphic extension of the slice source \(S_U\) to \(|\operatorname{Im}y|<\rho\). To apply the smoothing theorem, rescale a backward physical interval of length \(c(T-t)\) and choose the fixed \(c>0\) sufficiently small for the normalized \(L^\infty\) datum bound. A Cauchy estimate on a slightly smaller tube controls the first velocity derivatives and hence \(S_U\). Increase \(M_0\) to bound the difference of any two source slices on this tube. [Guberović, bounded-data analytic smoothing](https://doi.org/10.3934/dcds.2010.27.231) · [Quantitative formulation, Theorem 2.1](https://link.springer.com/article/10.1007/s00021-024-00888-x#Sec2)

Let \(f\) be such a source difference, with \(|f|\le\varepsilon\le M_0\) on a real ball of radius \(r\) about \(x_c\). Take \(h\le\min(r/2,\rho/16)\). For any line through a real center \(x\), the restriction to its complex disk of radius \(\rho\) is holomorphic and bounded by \(M_0\). If this restriction has real bound \(e\) on \([-h,h]\), interpolate it at \(n+1\) equally spaced nodes in that segment. At any real point of \([-2h,2h]\), the sum of the absolute Lagrange coefficients is at most \((3n)^n/n!\le9^n\). On the circle of radius \(\rho/2\), each factor of the interpolation remainder is bounded by \(3h/(\rho/2-h)\le3/7\), and the factor from the last Cauchy denominator is at most two. Thus the real bound on \([-2h,2h]\) is at most \(9^n e+2M_0\,2^{-n}\). Choosing \(n\) at the integer part of \(\log_{18}(M_0/e)\) gives a bound by \(5M_0(e/M_0)^\theta\), with \(\theta=\log 2/\log 18\). If this integer is zero, the original analytic bound suffices for the same conclusion. Zero initial error follows by analyticity.

Step the real center along the line in increments of \(h\). Each next short segment is contained in the preceding doubled segment. Applying this on lines from \(x_c\) to points in \(B_M\) gives

\[
\|f\|_{L^\infty(B_M)}
\le 5^{1/(1-\theta)}M_0(\varepsilon/M_0)^{\theta^{N}},
\qquad
N=1+\lceil(M+|x_c|)/h\rceil .
\]

For the corresponding pressure difference \(Q\), solve the Poisson equation on \(B_M\) by the Newton potential of \(f\mathbf 1_{B_M}\) and a harmonic remainder. The potential is bounded by \(CM^2\|f\|_{L^\infty(B_M)}\) on that ball. The harmonic part has oscillation on any fixed \(B_R\), for \(M\ge4R\), bounded by \(CR/M\) times its supremum on \(B_M\), using the interior gradient estimate. Centering and the uniform logarithmic pressure bound therefore give

\[
\|Q\|_{L^\infty(B_R)}
\le C_D\frac{R}{M}\bigl(1+\log(2+M)\bigr)
 +CM^2\,5^{1/(1-\theta)}M_0(\varepsilon/M_0)^{\theta^N}.
\]

First choose \(M\) for the desired harmonic error, then make \(\varepsilon\) small for the source term. The resulting modulus makes the finite local stress tests quantitative once the Type I and concentration constants are fixed. Uniform source derivative bounds permit the error on the observed ball to be tested by finitely many small smooth-ball averages, using the stress-moment formula above.

The scalar's own equation gives a flux formulation of the remaining convergence question. Write \(A_{ij}=\partial_jU_i\), \(b=y/2+U\) and \(H=\nabla^2P\). Differentiating the momentum equation gives

\[
(\partial_s-\Delta+b\cdot\nabla)A=-A-A^2-H.
\]

Using the product rule, \(\operatorname{tr}A=0\), and \(\operatorname{tr}A^3=3\det A\), it follows that

\[
\begin{aligned}
(\partial_s-\Delta+(y/2)\cdot\nabla+2)S_U
={}&-\operatorname{div}\bigl(U S_U+2(\operatorname{cof}A)^T U+2A\nabla P\bigr)\\
&-2\sum_{i,j}\partial_i\partial_j
   \biggl(\sum_k\partial_kU_i\,\partial_kU_j\biggr).
\end{aligned}
\]

The cofactor term uses the Piola identity \(\operatorname{div}((\operatorname{cof}A)^TU)=3\det A\). For the pressure term use \(\partial_i A_{ij}=0\), so \(\operatorname{tr}(AH)=\operatorname{div}(A\nabla P)\). For the last term use \(\nabla\cdot\partial_k U=0\) to identify \(\operatorname{tr}((\partial_k A)^2)\) as a double divergence. Thus all the terms that can prevent decay of the damped scalar evolve through spatial fluxes. The temporal Type I bounds control their magnitudes on the similarity scale. Convergence or cancellation of those fluxes still requires an additional argument.

#### One-slice axisymmetry under the temporal Type I bound

The temporal Type I bound also suffices for the one-slice test of axisymmetry. Use the finite-energy whole-space setting of the previous subsection and suppose \((x_0,T)\) is singular. Fix any \(r>0\) and \(1\le p<\infty\). At every sufficiently late similarity time the distance in \(L^p(B_r)\) from \(U(s)\) to its azimuthal average is bounded positively from below, even when the axis through \(0\) can change between slices.

If the bound fails, choose a sequence of physical times \(t_j\uparrow T\) with vanishing distance, and rotate to put each selected axis along \(e_3\). Rescale space by \(\lambda_j=\sqrt{T-t_j}\) and time by \(\lambda_j^2\) around \((x_0,T)\) so that the selected slices lie at time \(-1\). On compact negative-time intervals the global velocity bound and interior spatial estimates give local compactness. The time derivative is bounded on those intervals by the momentum equation and the uniform pressure gradient bound obtained by the kernel split in the temporal Type I criterion. The limit is bounded on each compact negative-time interval and is mild there. The whole-space Duhamel formula passes to the limit by local uniform convergence and the integrable time singularity of the projected heat kernel against the uniformly bounded stresses.

The temporal Type I bound also gives uniform scaled local energy, dissipation and pressure oscillation near \((x_0,T)\). Rescaling, subtracting the spatial pressure average on a fixed ball and passing to the limit gives \(u_\infty\in L^3\) and an associated \(p_\infty\in L^{3/2}\) on any fixed backward cylinder about \((0,0)\). For the velocity use the scaled \(L^\infty_t L^2_x\) and \(L^2_t H^1_x\) bounds and interpolation. The pressure bound is the scaled \(L^{3/2}\) oscillation estimate itself. These limits agree with the mild pair at negative times, up to a time-dependent pressure. [Scale-invariant bounds from temporal Type I](https://arxiv.org/abs/1906.08225) · [Interior estimate of Seregin and Zajączkowski](https://www.mathnet.ru/eng/znsl196)

The limit slice at \(-1\) is axisymmetric on \(B_r\). It is real analytic in space by the interior analyticity theorem, so the difference with any axial rotation vanishes on all of \(\mathbb R^3\) by analytic continuation. Bounded mild uniqueness then gives axisymmetry on every interval \([-1,t_1]\) with \(t_1<0\). The limiting solution retains the global temporal bound. The local Seregin–Šverák theorem for axisymmetric temporal Type I solutions, with the integrability bounds just obtained, makes \((0,0)\) regular for this limit. [Spatial analyticity, Section 2.1](https://arxiv.org/html/2609.20803v2#S2.SS1) · [Local axisymmetric regularity, Theorem 1.1](https://arxiv.org/pdf/0804.1803)

But at every fixed \(t\in(-1,0)\) the original \(L^3\) concentration theorem applies at \(T+\lambda_j^2t\) for large \(j\). Passing to the locally uniform limit gives \(\|u_\infty(t)\|_{L^3(B_{R_1\sqrt{-t}})}\ge c_1\) with the same constants for each \(t\). Local boundedness near \((0,0)\) would make these norms tend to zero. This proves the gap on each fixed similarity ball without any spatial decay assumption. [Localized \(L^3\) concentration](https://arxiv.org/abs/1812.09115)

#### One-slice departure from curl eigenfields and planar flows

Under the same hypotheses, at a singularity each of the following quantities has a positive lower bound for all sufficiently late \(s\), for every fixed \(r>0\) and \(1\le p<\infty\):

\[
\inf_{\kappa\in\mathbb R}\|\operatorname{curl}U(s)-\kappa U(s)\|_{L^p(B_r)},
\qquad
\inf_{|e|=1}\|(e\cdot\nabla)U(s)\|_{L^p(B_r)} .
\]

For the first, rescale a sequence with vanishing deficit as in the one-slice axisymmetry argument. The velocity and its first spatial derivatives converge locally uniformly on compact negative-time intervals by the derivative bounds. If \(|\kappa_j|\) is unbounded, the uniform vorticity bound and vanishing deficit make the limit slice vanish on \(B_r\). Analyticity then gives zero on the whole slice, contradicting \(L^3\) concentration at time \(-1\). Otherwise pass to \(\kappa_j\to\kappa\), and analyticity extends \(\operatorname{curl}u_\infty(-1)=\kappa u_\infty(-1)\) to the whole slice. Put \(w=u_\infty(-1)\). Incompressibility gives \(-\Delta w=\kappa^2w\), and \(w\times\operatorname{curl}w=0\) makes its nonlinear term a gradient. The forward evolution \(e^{-\kappa^2(t+1)}w\) is then a bounded mild solution on \([-1,0)\), with the kinetic energy density absorbed into pressure. Bounded mild uniqueness forces the limit to be this evolution, contradicting concentration at times approaching zero.

For the second, choose a subsequence of directions converging to \(e\). The zero derivative \((e\cdot\nabla)u_\infty(-1)\) propagates from \(B_r\) to all space by analyticity. In coordinates with \(e=e_3\), put \(w(x_1,x_2)=u_\infty(-1,x_1,x_2,x_3)\). The scaled Morrey bound \(\int_{B_R}|u_\infty(-1)|^2\le M^2R\) holds for every fixed \(R\ge2\). Restricting to \(B^{(2)}_{R/2}\times[-R/2,R/2]\) and letting \(R\to\infty\) gives \(w\in L^2(\mathbb R^2)\). The horizontal velocity then has a global two-dimensional finite-energy evolution, smooth at positive elapsed times. The vertical component solves the passive advection-diffusion equation with this horizontal velocity and is bounded by its initial supremum. Lifting the planar solution gives a bounded three-dimensional mild solution on \([-1,0)\), so uniqueness and concentration again contradict each other. The conclusion concerns one spatial slice of a genuinely three-dimensional flow and allows the test direction to vary with the slice.

#### The nonlinear vorticity term on a local time interval

Still under temporal Type I, a singular point requires a positive integral of the nonlinear vorticity term on every sufficiently late comparison interval of one fixed length. For any \(r>0\) and \(1\le p<\infty\), there exist \(L,\delta>0\) such that

\[
\int_{s_0}^{s_0+L}\|\operatorname{curl}(U(s)\times\Omega(s))\|_{L^p(B_r)}\,ds
\ge\delta
\]

for all sufficiently late \(s_0\). The test acts on the curl of the Lamb vector and therefore ignores gradient components of the nonlinear term.

Let \(c_2>0\) be the normalized pointwise velocity lower bound supplied by \(L^3\) concentration in the temporal Type I proof. Choose \(L\) large enough that \(c_2 e^{L/2}>D\). If the integral can tend to zero along a sequence of interval starts, rescale at those starts to obtain a whole-space limit \(u_\infty(t)\) on the physical times \([-1,-e^{-L}]\). The temporal Type I bounds give compactness of the necessary spatial derivatives and the same uniform concentration at each slice. The vanishing integral implies
\(\operatorname{curl}(u_\infty(t)\times\operatorname{curl}u_\infty(t))=0\)
on \(B_{r\sqrt{-t}}\) at each such \(t\). Indeed the rescaled differential expression converges uniformly on the comparison cylinder, and the scale factors relating the two expressions are positive and bounded there. Each expression is real analytic in space by interior analyticity, so it vanishes on the whole slice. [Spatial analyticity](https://arxiv.org/html/2609.20803v2#S2.SS1)

The vorticity of the limit now solves the heat equation on the comparison interval. It is bounded there and equals the heat evolution of the vorticity at \(-1\). Consequently \(u_\infty(t)-e^{(t+1)\Delta}u_\infty(-1)\) is bounded, curl free and divergence free on all space, hence a spatial constant. That constant vanishes by the Morrey energy bound. The limit obeys \(\int_{B_R}|u_\infty(t)|^2\lesssim R\) for large \(R\) at each fixed \(t\), by rescaling the original small-radius bound and passing to the limit. The heat evolution of the initial slice has the same growth bound by Jensen's inequality for the heat kernel, using \(B_R-z\subset B_{R+|z|}\) in the convolution. A nonzero constant would have energy of order \(R^3\). Thus the limit is the heat evolution of its bounded initial slice and has supremum at most \(D\). At \(t=-e^{-L}\) concentration requires a value at least \(c_2 e^{L/2}>D\), a contradiction. This gives a local nonlinear condition directly on the vorticity equation.

It suffices to check finitely many smooth tests of the stress on the comparison cylinder \((0,L)\times B_r\). Indeed, the restrictions of the late nonlinear vorticity terms \(\operatorname{curl}(U\times\Omega)(s_0+\cdot,\cdot)\) have compact closure in local distributions by the rescaled velocity derivative bounds. The preceding argument excludes the zero distribution from the set of limit points as \(s_0\to\infty\). Cover that compact set by strict nonzero test pairings, and take a finite subcover. For some finite tests and a common positive threshold, at least one pairing exceeds the threshold in absolute value on every sufficiently late interval. Since \(\operatorname{curl}(U\times\Omega)=-\operatorname{curl}\operatorname{div}(U\otimes U)\), the corresponding pairing with a space-time test vector \(\varphi\) is

\[
\sum_{i,j}\int_0^L\!\int_{B_r} U_i(s_0+\sigma,y)U_j(s_0+\sigma,y)
\partial_j(\operatorname{curl}\varphi(\sigma,y))_i\,dy\,d\sigma .
\]

#### Asymptotic pressure periods

Under the same temporal Type I hypotheses, call \(a\in\mathbb R\) an asymptotic pressure period if \(P(s+a)-P(s)\to0\) distributionally on every fixed similarity ball. A singularity permits only the zero period or the integer multiples of one positive fundamental period. In particular, two nonzero periods with irrational ratio imply regularity even if \(P(s)\) itself keeps changing over longer time scales.

To see this, first obtain a uniform modulus of continuity in \(s\) for \(P\) on any fixed ball \(B_R\). The similarity momentum equation plus the uniform spatial derivative bounds make \(U_s\) and \(\nabla U_s\) bounded on each \(B_M\), uniformly at late times. For \(M>2R+2\), split the stress into a cutoff on \(B_{2M}\) equal to one on \(B_M\), and its complement. On the cutoff, a time increment \(h\) changes the stress and its first derivatives by \(O_M(|h|)\). The local principal value and the integrable part of the cutoff kernel then give \(O_{M,R}(|h|)\) for the centered pressure increment. In the complementary piece the centered kernel \(K(y-z)-K(-z)\) has magnitude at most \(C_R|z|^{-4}\) for \(|y|\le R\). The stress is bounded, so this part is \(O_R(M^{-1})\) uniformly in time. First increase \(M\), then decrease \(|h|\) to obtain the uniform modulus.

Spatial equicontinuity and centering make the distributional period condition equivalent to uniform convergence of each pressure increment on fixed balls. Telescoping increments and shifting the starting time show that the set of such periods is an additive subgroup of \(\mathbb R\). The uniform time modulus makes it closed. If it is all of \(\mathbb R\), then for any fixed \(L\) a finite net of periods in \([0,L]\) plus the time modulus gives vanishing pressure excursion on this whole interval as \(s_0\to\infty\), on every fixed ball. The finite-interval argument in the temporal Type I criterion then implies regularity. Hence a singularity requires a proper closed subgroup of \(\mathbb R\), which has the stated form.

There is a corresponding rotation test. Suppose \((a,R)\) and \((b,S)\) are two asymptotic symmetries of the pressure, in the sense that \(P(s+a,R^{-1}y)-P(s,y)\) and \(P(s+b,S^{-1}y)-P(s,y)\) tend to zero on similarity balls in distributions. If \(a/b\) is irrational and \(R,S\) generate a dense subgroup of \(SO(3)\), then the point is regular. For example, rotations through irrational multiples of \(2\pi\) about two nonparallel axes satisfy the density assumption.

Indeed, the set of asymptotic symmetries is a closed subgroup of \(\mathbb R\times SO(3)\) by the same telescoping and equicontinuity. Its zero-time subgroup \(K\subset SO(3)\) contains the commutator of \(R,S\), which is nontrivial because the closure of two commuting rotations would be abelian. The subgroup \(K\) is normalized by \(R,S\), and therefore by all of \(SO(3)\) by closedness and density. A nontrivial closed normal subgroup of \(SO(3)\) is the whole group. In fact a zero-dimensional closed subgroup is finite, and any finite normal subgroup of this connected group is central. A positive-dimensional normal subgroup has a nonzero Lie algebra ideal, which must be all of \(\mathfrak{so}(3)\). Thus both rotations can be removed from the asymptotic symmetries by composition with elements of \(K\), leaving the two incommensurate pure periods. This argument applies to pressure alone.

#### A time-averaged pressure gradient condition

In the whole-space Type I setting above, the backward diffusion also gives a necessary mean-square condition on the pressure gradient relative to any fixed shape. Start the diffusion at \(s_1\) from the centered Gaussian \(g(y)=(4\pi)^{-3/2}e^{-|y|^2/4}\), and write \(\rho_r\) for its spatial density at backward time \(r\). In the following integrals \(U,Q,\Omega\) are evaluated at \((s_1-r,y)\), and \(0\le r\le L=s_1-s_0\). Set

\[
\begin{aligned}
H(r)&=\int \rho_r\log(\rho_r/g)\,dy,&
I_L&=\int_0^L\!\int|\nabla\log(\rho_r/g)|^2\rho_r\,dy\,dr,\\
A_L&=\int_0^L\!\int |U|^2\rho_r\,dy\,dr,&
B_L&=\int_0^L\!\int |\nabla Q|^2\rho_r\,dy\,dr .
\end{aligned}
\]

For \(Q=P-P_*\) and \(M=\|\Pi-Q\|_\infty\) over the comparison interval, a singularity satisfies

\[
\bigl[\gamma(L-1)-2M\bigr]_+^2
\ \le\ \bigl(A_L-I_L-2H(L)\bigr) B_L .
\tag{5a}
\]

The same \(\gamma\) as in (1) is valid for this Gaussian initial law because its initial second moment is six. Estimate (5a) bounds the ability of pressure to offset the enstrophy using the current of the diffusion and keeps both entropy terms with their signs.

In detail, \(\rho_r\) solves \(\partial_r\rho_r=\nabla\cdot(\rho_r J_r)\), where \(J_r=\nabla\log(\rho_r/g)+U\). If \(f_r=\rho_r/g\), its equation is
\(\partial_r f_r=\Delta f_r+(-y/2+U)\cdot\nabla f_r-(y\cdot U/2)f_r\).
The bounded zeroth-order coefficient gives \(e^{-Dr/2}\le f_r\le e^{Dr/2}\) by the maximum principle with \(f_0=1\). On each finite time interval the spatial derivatives used for integration by parts have at most polynomial growth after removing the Gaussian weight. For example, the Feynman–Kac representation of \(f_r\) can be differentiated in the starting point. Its diffusion has uniformly bounded spatial derivative of the drift, and the spatial derivative of the potential \(y\cdot U/2\) grows at most linearly by the interior derivative bound. The differentiated flow and its first moment give the polynomial bound, so Gaussian tails justify the integrations by parts.

The entropy equation and \(H(0)=0\) give

\[
\begin{aligned}
H'(r)
&=-\int \nabla\log(f_r)\cdot J_r\,\rho_r\,dy,\\
\int_0^L\!\int |J_r|^2\rho_r\,dy\,dr
&=A_L-I_L-2H(L).
\end{aligned}
\]

In particular \(I_L+2H(L)=-\frac12\int_0^L\int y\cdot U\,\rho_r\,dy\,dr+H(L)\), by integrating \(U\cdot\nabla f_r\) against \(g\) and using \(\nabla\cdot U=0\). The drift contribution here measures a radial velocity bias in this diffusion law.

Applying the backward formula to \(\Pi-Q\) gives
\(\int_0^L\int|\Omega|^2\rho_r=\Delta\mathbb E(\Pi-Q)+\int_0^L\int\mathcal G_{s_1-r}Q\,\rho_r\),
where \(\Delta\mathbb E\) is the change between backward times \(0\) and \(L\). In the last integral, spatial integration by parts gives \(\int\mathcal G_{s_1-r}Q\,\rho_r=-\int J_r\cdot\nabla Q\,\rho_r\). Cauchy–Schwarz and the lower vorticity expectation from (1) prove (5a). The argument allows any smooth pressure reference \(P_*\) with the spatial bounds in (5), including a temporal mean over the comparison interval.

There is also a version in terms of Lebesgue norms on a fixed ball. For \(L\) sufficiently large and a uniformly bounded family of reference shapes, (5a) and \(A_L\le D^2L\) give \(B_L/L\ge\gamma^2/(4D^2)\). The first unit of backward time contributes at most \(\|\nabla Q\|_\infty^2\). With the same Brownian path and Gaussian initial point, the backward diffusion stays within \(2D\) of the free Ornstein–Uhlenbeck path by the integrated drift formula. Thus the tails of its marginals are bounded uniformly in \(r\), and a fixed ball \(B_{R_P}\) can be chosen so that the exterior contributes at most \(\gamma^2 L/(16D^2)\). To bound the interior contribution from above for \(r\ge1\), condition at \(r-1\), use Girsanov and Cauchy–Schwarz on the final unit interval, and bound the free endpoint Gaussian density from above. This gives

\[
\int_{B_{R_P}}|\nabla Q(s_1-r,y)|^2\rho_r(y)\,dy
\ \le\ C_D\|\nabla Q(s_1-r)\|_{L^4(B_{R_P})}^2.
\]

Consequently the average of \(\|\nabla(P(s)-P_*)\|_{L^4(B_{R_P})}^2\) over \([s_0,s_1]\) is bounded positively from below at a singularity, uniformly over sufficiently long late intervals and over reference shapes obeying the fixed spatial bounds. It would suffice for regularity to find arbitrarily long comparison intervals with these means tending to zero. This formulation admits pressure variation on a set of times of vanishing relative measure.

Both (5a) and the fixed-ball gradient condition extend to the temporal Type I setting of the preceding subsection. Take \(P_*(0)=0\) with its first three derivatives uniformly bounded. Replace \(2M\) by a uniform bound for the two endpoint expectations of \(|\Pi-Q|\), using its linear growth and the second moment. The coefficient \(y\cdot U/2\) in the equation for \(f\) now has linear growth. On a finite interval the Feynman–Kac diffusion with drift \(-y/2+U\), started at \(y\), stays within \(2D\) of the free process with the same initial point and noise. Its path supremum is therefore bounded by \(|y|+2D\) plus the supremum of a centered Ornstein–Uhlenbeck path, which has finite exponential moments on the interval. Applying this to the potential and using Jensen's inequality for the lower estimate gives \(e^{-C_L(1+|y|)}\le f_r(y)\le e^{C_L(1+|y|)}\) for \(r\le L\). Differentiating the representation yields the same upper growth bound for \(\nabla f\) with an increased constant, since the derivative of the potential is at most linear and the spatial derivative of the drift is uniformly bounded. The Gaussian weight still justifies the entropy calculation and spatial integration by parts. The proof of the fixed-ball condition only uses the uniform gradient bound and the uniform tails of the diffusion, both valid under the temporal envelope.

For the temporal Type I class, this time-averaged condition can be tested using velocity stress alone on any chosen fixed similarity ball \(B_r\). On a long late interval \(I\) take \(P_*=P(t)\) for any \(t\in I\) in the fixed-ball gradient condition. Averaging again in \(t\) gives

\[
\mathbb E_{s,t\in I}
\|\nabla P(s)-\nabla P(t)\|_{L^4(B_{R_P})}^2\ge c_0>0
\]

at a singularity, where \(s,t\) are independent uniform times on \(I\). The squared distance is bounded above, say by \(M_0\), so it is at least \(c_0/2\) with probability at least \(c_0/(2M_0)\). The pressure slices are relatively compact also in \(C^1_{\rm loc}\), by the derivative estimates. Apply the finite stress-moment argument to pairs whose pressure gradient distance is at least \(\sqrt{c_0/2}\). These pairs are separated by finitely many tests \(\phi_j\in C_c^\infty(B_r)\), with at least one moment difference of magnitude greater than a fixed \(\delta>0\) for each pair. Set \(m_j(s)=\langle S_U(s),\phi_j\rangle\). Since the two times are independent,

\[
2\sum_j\operatorname{Var}_{I}(m_j)
=\mathbb E_{s,t\in I}\sum_j |m_j(s)-m_j(t)|^2
\ge \delta^2 c_0/(2M_0).
\]

Thus vanishing time variance of every such test along arbitrarily long late intervals suffices for regularity. The finite sensor statement gives a quantitative obstruction for any proposed singular trajectory under the temporal envelope, with tests supported in one arbitrarily small similarity ball.

For a rigidly rotating pressure with \(\partial_sP=-\alpha\partial_\phi P\), write \(\overline P\) for its azimuthal average. In (4), integrate \(\partial_\phi\) by parts against \(\rho_r\). The Gaussian is rotation invariant and \(\int\overline P\,\partial_\phi\rho_r\,dy=0\). It follows that

\[
\bigl[\gamma(L-1)-2\|\Pi\|_\infty\bigr]_+^2
\le \alpha^2 I_L\int_0^L\!\int r_\perp^2|P-\overline P|^2\rho_r\,dy\,dr .
\]

#### Local pressure-source variation in a counterrotating profile

Let \(U\) be a bounded nonzero periodic similarity profile in the uniform spatial weak \(L^3\) class. Assume its physical solution is mild on negative-time slabs. Use normalized phase \(\theta=s/S\), and let \(\mathcal T=\partial_i\partial_j(U_iU_j)=-\Delta P\) be the canonical pressure source. Suppose the proper half-turn \(R_*\) about the first coordinate axis preserves the vector field at each phase. Write \(L=(e_3\times y)\cdot\nabla\) for the angular derivative of a scalar. For every real \(\beta\) and every nonempty open spatial patch \(O\), at least one nonzero temporal harmonic of \((\partial_\theta+\beta L)\mathcal T\) is nonzero on \(O\), in the distributional sense. Thus a pressure source of a nonzero profile with this symmetry cannot locally follow one rigid rotation through all phases, even on a patch entirely in the upper half-space. [Spatial analyticity of mild velocities, Lemarié-Rieusset](https://archive.numdam.org/articles/10.1016/j.crma.2004.01.015/)

Indeed, the physical bounded mild solution has a locally uniform positive spatial analyticity radius on compact negative-time slabs. This applies to the full phase cycle after converting back to similarity coordinates. Each time Fourier coefficient \(\mathcal T_n(y)\) is therefore real analytic on \(\mathbb R^3\), by the uniform local bounds on the analyticity radius and derivative constants. If all nonzero phase harmonics of the directional derivative vanished on \(O\), then \((2\pi in+\beta L)\mathcal T_n=0\) everywhere for every \(n\ne0\), by analytic continuation on connected real space. The scalar \(\mathcal T_n\) is invariant under \(R_*\), while \(L\) changes sign under conjugation by \(R_*\). Applying the half-turn gives \((2\pi in-\beta L)\mathcal T_n=0\). Addition gives \(\mathcal T_n=0\) for all \(n\ne0\).

The bounded velocity and the weak \(L^3\) bound give \(U\in L^4\) uniformly in phase by integrating its distribution function up to the velocity cap. The canonical pressure is consequently in \(L^2\). A constant pressure source gives a constant pressure in phase, since the difference of two such slices would be harmonic and in \(L^2\). With \(\partial_sP=0\), equation (3) and the backward diffusion on a long interval bound the time integral of its expected enstrophy by the two endpoint expectations of \(\Pi\). Those are uniformly bounded using the linear spatial growth of \(\Pi\) and the diffusion moment bound. If any slice had nonzero vorticity, positivity on a spatial ball would persist on an interval of phases and repeat every period. The diffusion's lower density on that ball for all backward times at least one would make the time integral grow without bound. Thus all slices are curl-free. Boundedness, incompressibility and the weak \(L^3\) bound then give \(U=0\), a contradiction.

There is a finite set of local tests for the same obstruction. Fix the velocity and weak \(L^3\) caps, a compact interval of positive periods, a bounded interval of comparison speeds \(\beta\), the half-turn, and a lower bound \(\max_{\theta,y\in\overline{B_R}}|U(\theta,y)|\ge\kappa>0\) in a fixed ball. The profile family is compact for local convergence after taking its closure. Bounded mild compactness on physical slabs passes the equation to limits, periodicity passes after normalizing the phase, and the velocity lower bound passes on the compact phase-space set. Pressure sources converge in distributions since they are double divergences of the locally convergent velocity stresses. For each limiting profile and speed, the preceding argument gives a smooth local test of zero phase mean whose pairing with \((\partial_\theta+\beta L)\mathcal T\) is nonzero. Continuity and a finite subcover give finitely many such tests and a common positive lower bound on the maximum absolute pairing. All the pairings can be evaluated as integrals of \(U_iU_j\) against differentiated test functions. The compactness argument does not give the number of tests or a numerical lower bound. The bound concerns the exact equations and a bounded family of comparison speeds. It gives no exclusion of profiles with a nonzero local defect.

The exact obstruction also allows locally integrable comparison speeds \(\beta(r,z)\) constant along each azimuthal circle and independent of phase. Choose an open cylindrical product box away from the axis inside the patch. Taking a nonzero temporal Fourier coefficient extends the directional identity from the azimuthal interval to the full circle by spatial analyticity at almost every \((r,z)\) in the box. The subsequent azimuthal Fourier coefficient obeys

\[
 (2\pi n+m\beta(r,z))\mathcal T_{m,n}(r,z)=0
\]

for each \(m\) and \(n\ne0\). If the profile is nonzero, some \(\mathcal T_{m,n}\) with \(n\ne0\) is nonzero by the stationary-pressure argument. This coefficient is analytic on \((0,\infty)\times\mathbb R\), so its zero set has measure zero there. It requires \(m\ne0\) and pins \(\beta\) almost everywhere in the product box to the single value \(-2\pi n/m\). The constant-speed argument applied on that box now gives the contradiction. The step that forces the speed to be constant on the box uses no half-turn symmetry. The half-turn excludes that constant-speed alternative.

If the observation region is invariant under \(R_*\), the finite test statement allows arbitrary time-dependent scalar comparison speeds without a size bound. Take supports invariant under \(R_*\) and tests even under the half-turn. The angular contribution then vanishes identically by oddness, phase by phase. The time derivative is even, and a test detecting it on the invariant region can be made even by angular reflection and averaging. The compactness argument can thus be applied to \(\partial_\theta\mathcal T\) alone on this region.

#### A pressure criterion uniform in the comparison rotation speed

In the temporal Type I setting above, assume the similarity slices at the proposed singular point have the same half-turn symmetry \(R_*\). Fix a comparison interval \(I\) and its midpoint \(s_c\). Let \(p_0\) be a centered comparison pressure with the common derivative bounds, \(V_0=\nabla p_0\), and \(T_\varphi\) the unitary action of an axial rotation on vector fields in \(Y=L^2(B_R;\mathbb R^3)\). If \(H\) acts by the half-turn, then \(H T_\varphi H=T_{-\varphi}\). Use the even part \(E=(V_0+HV_0)/2\) of the comparison gradient at the midpoint. For any even trajectory \(V(s)\) and any real \(\alpha\),

\[
 \left(\fint_I\|V(s)-E\|_Y^2\,ds\right)^{1/2}
 \le 5\left(\fint_I\|V(s)-T_{\alpha(s-s_c)}V_0\|_Y^2\,ds\right)^{1/2}.
\tag{5r}
\]

To see this, decompose into the orthogonal real angular frequencies. At frequency \(m>0\) the rotation acts as \(\cos(m\varphi)I+\sin(m\varphi)J_m\), where \(J_m\) is an isometry interchanging the even and odd subspaces. Write the comparison gradient as \(E+O\) in these subspaces. Over a centered time interval the even–odd cross terms in the two square integrals vanish, since they contain one sine and one even function of the angle. At this frequency the mean squared distance from the rotating orbit to \(E\) is the mean of \(2(1-\cos(m\varphi))\|E\|^2+\|O\|^2\). The odd part of the orbit has mean square equal to the mean of \(\sin^2(m\varphi)\|E\|^2+\cos^2(m\varphi)\|O\|^2\). On any centered angular interval, the first scalar weight is bounded in average by 16 times the corresponding sine square, and the average cosine square is at least \(1/4\). Indeed, on \([0,x]\) with \(x\le1\) one can use \(\sin t\ge t/2\), \(\cos t\ge1/2\), and \(2(1-\cos t)\le t^2\). For \(x\ge1\) both trigonometric squares have integral at least \(x/2-1/4\ge x/4\), while the first weight is at most four pointwise. The zero-frequency case follows directly. After summing the frequency bounds, take square roots and use that the odd part of the orbit is a projection of its difference from \(V(s)\). This proves (5r).

Apply (5r) to \(V=\nabla P\) on the ball from the fixed-ball pressure-gradient criterion. The centered pressure with gradient \(E\) has the required derivative bounds. With uniformly bounded gradients, \(\|V-E\|_{L^4(B_R)}^2\le\|V-E\|_\infty\|V-E\|_{L^2(B_R)}\). Thus if the right side of (5r) tends to zero on a sequence of arbitrarily long late comparison intervals, the time mean of \(\|V-E\|_4^2\) tends to zero as well. The fixed-ball criterion excludes a singular point. The comparison speed and the midpoint pressure may change between intervals without any speed bound. The argument requires the half-turn symmetry of the actual trajectory.

If the reference is a rotated pressure slice of the actual velocity trajectory, the criterion can be tested using finitely many pressure-source moments on any one open patch. The pressure and stress pairs consisting of a late slice and any rotated late slice have compact sets of local limits. On this set, two sources agreeing on the patch give the same centered pressure everywhere by analyticity and the harmonic-growth argument above. For any given positive threshold of the pressure-gradient discrepancy in \(Y\), a finite set of smooth source tests on the patch therefore detects every pair at or above that threshold, with a common positive test discrepancy. This follows by separating each such compact pair and taking a finite subcover. At a singular point (5r), the fixed-ball lower bound and uniform pressure gradient bounds give a lower bound on the fraction of each sufficiently long late interval where the rotating comparison discrepancy exceeds a fixed positive threshold. The finite patch tests then give a positive lower bound on the mean sum of the squared moment discrepancies, uniformly in the reference slice and comparison speed. These moments can be evaluated on velocity stresses by integration by parts. The compactness proof does not compute the thresholds or test functions.

Since \(I_L+H(L)=-\tfrac12\int_0^L\int y\cdot U\,\rho_r\le DL/2\), letting \(L\) grow gives the necessary bound \(|\alpha|\|r_\perp(P-\overline P)\|_\infty\ge\gamma\sqrt{2/D}\). For this condition the pressure amplitude carries one spatial weight and requires no angular derivative.

#### Rotating Bernoulli identity using angular momentum

Let \(a\) be the angular velocity vector and \(A y=a\times y\). A rigidly rotating physical similarity field has \(\partial_sP=-(Ay)\cdot\nabla P\) in a rotating pressure gauge. In rotating coordinates write \(V\) for the velocity, \(\omega=\operatorname{curl}V\), \(b=y/2+V-Ay\), and \(\mathcal L_b=-\Delta+b\cdot\nabla\). The angular momentum component \(M=(Ay)\cdot V\) satisfies

\[
\mathcal L_b M=-(Ay)\cdot\nabla P-2a\cdot\omega .
\]

Indeed, the mixed Laplacian term is \(-2\sum_i (Ae_i)\cdot\partial_i V=-2a\cdot\omega\). In the first-order term, \((Ab)\cdot V\) cancels the contributions of \(V/2+AV\) paired against \(Ay\), using \(A^T=-A\). Subtracting this equation from (3) in rotating coordinates yields the pressure-independent source

\[
\mathcal L_b(\Pi-M)=-|\omega|^2+2a\cdot\omega
=|a|^2-|\omega-a|^2 .
\tag{5b}
\]

The diffusion for \(-\mathcal L_b\) has an invariant probability density \(\rho\). Its linear drift is an Ornstein–Uhlenbeck drift plus a skew matrix and its additional drift is bounded. The Lyapunov estimate on \(|y|^2\) is unaffected by the skew matrix, giving tightness of the time-averaged transition laws, and uniform ellipticity gives a smooth strictly positive density. The invariant law has Gaussian tails: the explicit linear-drift variation of constants bounds the displacement from the linear diffusion by \(2\|V\|_\infty\), and a solution started at zero has a Gaussian linear term of uniformly bounded covariance. The time-averaged laws inherit this bound. Stationarity and cutoffs in (5b) now give

\[
\int |\omega|^2\rho=2a\cdot\int\omega\rho,
\qquad
\int |\omega-a|^2\rho=|a|^2 .
\tag{5c}
\]

For a nonzero decaying profile the occupation enstrophy is strictly between \(0\) and \(4|a|^2\). Equality at the upper endpoint would give constant vorticity by equality in Cauchy–Schwarz and positivity of \(\rho\). The lower endpoint would imply the decaying solenoidal field is harmonic. In particular any candidate with a nonpositive component of mean vorticity along its rotation vector is impossible, regardless of its pressure. This is a constraint on the invariant density of the candidate's own drift.

For a solenoidal approximate rotating profile with residual \(F=-\Delta V+b\cdot\nabla V+V/2+AV+\nabla P\), the right side of (5b) gains \(b\cdot F-\operatorname{div}F\). Consequently the exact residual version of (5c) is

\[
\int (|\omega|^2-2a\cdot\omega)\rho
=\int (b+\nabla\log\rho)\cdot F\,\rho .
\tag{5d}
\]

The stationary equation is \(\operatorname{div}(\rho(b+\nabla\log\rho))=0\), so the right side is unchanged by adding a gradient to the residual. Thus a lower bound on the absolute left side gives a lower bound on the projected residual after bounding the stationary current. For \(g=(4\pi)^{-3/2}e^{-|y|^2/4}\), stationarity of relative entropy gives
\[
I_\rho:=\int|\nabla\log(\rho/g)|^2\rho
=-\int V\cdot\nabla\log(\rho/g)\rho
=-\tfrac12\int y\cdot V\,\rho .
\]
Here the angular drift is skew with respect to \(g\), and the second equality uses incompressibility. The second-moment balance then gives \(\int |y|^2\rho=6+4I_\rho\). In particular, if \(M_r=\sup_y|y\cdot V|\), Gaussian logarithmic Sobolev and Pinsker give \(\|\rho-g\|_1\le\sqrt{2I_\rho}\le M_r\), using \(\int(y\cdot V)g=0\) in the last bound. A pressure-free error test that only evaluates Gaussian integrals follows with \(h=|\omega|^2-2a\cdot\omega\):
\[
\left|\int h\rho-\int hg\right|
\le \tfrac12\operatorname{osc}(h)M_r .
\]
This estimate is most useful for a field with a small radial component. It does not control the intermediate angular velocities for a general profile. For a time-dependent angular velocity \(a(s)\) in fixed physical coordinates, the same subtraction replaces the pressure source in (3) by \((\partial_s+(a(s)\times y)\cdot\nabla)P\) and adds \(2a(s)\cdot\Omega-(a'(s)\times y)\cdot U\). Thus a nearly rotating pressure can be tested together with angular acceleration and mean vorticity.

For the entropy step, put \(f=\rho/g\) and test the stationary flux equation against a radial cutoff times a bounded smooth truncation \(\theta_M(f)\) of \(\log f\), with \(0\le f\theta'_M(f)\le1\) increasing to \(1\). The angular term in the interior integral vanishes because \(f\theta'_M(f)\nabla f\) is the gradient of a primitive and \(Ay\) preserves the Gaussian. In the cutoff derivative term, integrate \(\theta_M(f)\nabla f\) by parts using its primitive, bounded by \(\|\theta_M\|_\infty f\). All cutoff errors then tend to zero by the tail bound. Cauchy–Schwarz bounds \(\int g\theta'_M(f)|\nabla f|^2\) by \(\|V\|_\infty\) times its square root; the bound can first be used with the cutoff in place. Monotone convergence gives finite \(I_\rho\), and Cauchy–Schwarz then justifies the limit in the drift pairing.

#### Separating the axisymmetric and oscillating radial drift

Let \(R=y\cdot U\), let \(\overline R\) be its azimuthal average, and choose the zero-mean angular primitive \(q\) with \(\partial_\phi q=R-\overline R\) around the chosen axis. Suppose \(|U|\le M/(1+|y|)\) and set \(B=\tfrac12\operatorname{osc}(\overline R)\) and \(Q=\|q\|_\infty\). The Gaussian mean of \(\overline R\) is zero by incompressibility. For any smooth probability density \(\rho\) of finite relative Fisher information \(I(\rho|g)\), Gaussian logarithmic Sobolev and Pinsker give

\[
 \left|\int \overline R\,\rho\right|
 \le B\|\rho-g\|_1 \le B\sqrt{2I(\rho|g)}.
\]

For the remaining part, integrate by parts in angle. Then \(\partial_\phi \rho=\rho(e_3\times y)\cdot\nabla\log(\rho/g)\), giving

\[
 \left|\int(R-\overline R)\rho\right|
 \le Q\left(\int |y_\perp|^2\rho\right)^{1/2}I(\rho|g)^{1/2}.
\]

The diffusion started from \(g\) satisfies \(\int|y_\perp|^2\rho_r\le4+2M\) by the moment equation and \(|y_\perp\cdot U_\perp|\le M\). The bound also holds for the invariant law of a rotating profile. Thus, with \(B_r,Q_r\) evaluated on the physical slice at backward time \(r\), the nonstationary entropy identity gives

\[
 I_L\le \frac14\int_0^L[\sqrt2 B_r+\sqrt{4+2M}\,Q_r]^2\,dr .
\tag{5f}
\]

Indeed \(I_L+H(L)=-\tfrac12\int_0^L\int R\rho_r\), and one applies Cauchy–Schwarz in time and uses \(H(L)\ge0\). For a stationary rotating profile, the same argument bounds \(I_\rho^{1/2}\) by half the bracket. If \(\overline R=0\), the full moment identity \(\int|y|^2\rho=6+4I_\rho\) sharpens it to \(I_\rho\le 3Q^2/[2(1-Q^2)]\) when \(Q<1\).

For a field invariant under the cyclic rotation through \(2\pi/N\), the zero-mean primitive is convolution on that orbit with the zero-mean sawtooth on a period of length \(2\pi/N\). Its convolution norm is \(\pi/(2N)\), so \(Q\le\pi\|R-\overline R\|_\infty/(2N)\). Equation (5f) can therefore improve the Fisher factor in the rotating pressure-variation test when the axisymmetric radial component is small and the radial velocity oscillates rapidly in angle. For the stationary shifted Bernoulli test it bounds the error when replacing the invariant mean of \(|\omega|^2-2a\cdot\omega\) by its Gaussian mean, via the displayed total-variation estimate. These bounds still depend on the assumed velocity envelope and the axisymmetric part of the radial velocity.

#### Direct control of the radial occupation measure

For the invariant density of a rotating profile, let \(p(r)=r^2\int_{S^2}\rho(r\sigma)\,d\sigma\) be its radial density and \(g_r(r)\) the radial density of \(g\). Integrating the stationary flux over \(B_r\) gives an exact equation for their ratio,

\[
 \frac{d}{dr}\log\frac{p(r)}{g_r(r)}
 =-\frac{\int_{S^2} V(r\sigma)\cdot\sigma\,\rho(r\sigma)\,d\sigma}
         {\int_{S^2}\rho(r\sigma)\,d\sigma} .
\]

The rotational current is tangent to the sphere and the radial linear drift cancels that of the Gaussian. Given any nonnegative radial envelope \(a(r)\ge\sup_\sigma |V(r\sigma)\cdot\sigma|\), put \(D(r)=\int_0^r a(s)\,ds\). Comparing the logarithmic ratio at two radii and using normalization yields the bounds

\[
 \frac{1}{\int_0^\infty e^{|D(r)-D(s)|}g_r(s)\,ds}
 \le \frac{p(r)}{g_r(r)}
 \le \frac{1}{\int_0^\infty e^{-|D(r)-D(s)|}g_r(s)\,ds}.
\]

The normalized densities proportional to \(e^{-D}g_r\) and \(e^D g_r\) also bound the occupation measure in stochastic order when they are integrable. Indeed, the ratio of \(p\) to the lower density is increasing, and its ratio to the upper density is decreasing. Each normalized ratio crosses the value one at most once in the respective direction, which proves the comparison for every increasing test of radius. Under the reciprocal-distance velocity envelope the comparison densities are a Gaussian times at most polynomial factors.

For an angular observable \(h(r,\sigma)\), write \(\bar h(r)\) for its spherical average and set \(W_h=r\nabla_{S^2}(-\Delta_{S^2})^{-1}(h-\bar h)\) on the mean-zero functions of each sphere. Then \(W_h\) is tangent and \(\operatorname{div}W_h=-(h-\bar h)\), giving

\[
 \left|\int (h-\bar h)\rho\right|
 \le \sqrt{I_\rho\int |W_h|^2\rho}.
\]

The ratio bounds above control the remaining two radial integrals, using a spherical supremum for \(|W_h|^2\). This requires the displayed integrals to be finite and can be justified by cutoffs at the origin and infinity. Applied to \(R=y\cdot V\), whose spherical average is zero by incompressibility, it gives \(I_\rho\le\frac14\int|W_R|^2\rho\). Applied afterwards to \(|\omega|^2-2a\cdot\omega\), with \(a\) the angular velocity vector, it gives a necessary interval test for the shifted Bernoulli identity using velocity and vorticity on spheres. The estimate allows uncertainty in the invariant angular density through its relative Fisher information.

#### A residual test for approximate profiles

The same entropy identity gives a check on how much force would be required by a proposed similarity trajectory. For a smooth solenoidal trial \(U\) and smooth pressure \(P\), define its momentum residual by

\[
F=\partial_sU-\Delta U+(y/2+U)\cdot\nabla U+U/2+\nabla P .
\]

In the Bernoulli equation (3) the additional terms are \((U+y/2)\cdot F-\operatorname{div}F\). In fact the velocity equation gives the first term when paired against \(U+y/2\), and \(\Delta P=\operatorname{div}F-\sum_{i,j}\partial_iU_j\,\partial_jU_i\) gives the second. For the backward diffusion started from \(g\), integration by parts in the new divergence term combines the two into \(\int J_r\cdot F\,\rho_r\), where \(J_r=\nabla\log(\rho_r/g)+U\). Thus

\[
\int_0^L\!\int|\Omega|^2\rho_r\,dy\,dr
=\Delta\mathbb E(\Pi-Q)+\int_0^L\!\int J_r\cdot(F-\nabla Q)\rho_r\,dy\,dr .
\]

This identity holds when the fields have the spatial growth and differentiability used above, and \(F,\operatorname{div}F\) have at most polynomial growth. It does not require a pressure reconstruction before taking the residual. Replacing \(P\) by \(P+\psi\) changes \(F\) by \(\nabla\psi\), so for a fixed reference \(P_*\) both \(\Pi-Q\) and \(F-\nabla Q\) stay the same.

Let \(E_L=\int_0^L\int|\Omega|^2\rho_r\), let \(C_2\) bound the two endpoint expectations, and write \(J_L=A_L-I_L-2H(L)\). Cauchy–Schwarz gives

\[
[E_L-C_2]_+\le \sqrt{J_L}\,\|F-\nabla Q\|_{L^2(\rho_r\,dy\,dr)}.
\]

With canonical pressure this yields a lower bound on the solenoidal residual from a lower bound on the occupation enstrophy and an upper bound on the pressure gradient excursion. More generally the joint residual and pressure terms can be evaluated without overestimating them separately. A trial with a fixed nonzero vorticity concentration on a core ball at every slice has \(E_L\ge\gamma(L-1)\) by the same transition estimate, giving a positive lower rate when its pressure variation is too small. This gives a necessary test in addition to the averaged enstrophy identity and its finite-radius variants.

### A pressure condition at a slowly varying similarity scale

The diffusion argument extends to some faster concentration scales if the normalized velocity remains bounded above and below. Let \(\ell(t)>0\) be the chosen length, \(ds/dt=\ell(t)^{-2}\), \(U(s,y)=\ell(t)u(t,\ell(t)y)\), \(P(s,y)=\ell(t)^2p(t,\ell(t)y)\) in the centered gauge, and \(b=-\ell\ell_t\). Suppose, at sufficiently large \(s\),

\[
|U(s,y)|\le D/(1+|y|),\quad \|U(s)\|_\infty\ge c>0,\quad
\|\Omega\|_\infty\le K,\quad \|P\|_\infty<\infty,
\qquad m s^{-\theta}\le b(s)\le M s^{-\theta},
\]

where \(0<\theta<1\), \(0<m\le M<\infty\), and \(\int^\infty |b'|\,ds<\infty\). The cutoff proof of (2) gives a uniform positive \(\int_{B_{2R}}|\Omega(s)|^2\) using the stipulated lower bound \(c\). Put \(\Pi_b=P+\tfrac12|U|^2+b(s)y\cdot U\). The scaled velocity solves

\[
\partial_sU-\Delta U+(U+b(s)y)\cdot\nabla U+b(s)U+\nabla P=0.
\]

The spatial Bernoulli calculation with the scalar \(b(s)\) held fixed gives the same identity as before, with the extra derivative of \(b(s)y\cdot U\) on adding \(\partial_s\Pi_b\). Consequently

\[
(\partial_s-\Delta+(U+b(s)y)\cdot\nabla)\Pi_b
=P_s+b'(s)y\cdot U-|\Omega|^2.
\tag{6}
\]

For some \(q_*>3/2\) depending only on \(c,D,K,m,M\), and all sufficiently large \(S\), the resulting estimate is

\[
\int_{S/2}^{S}\|(P_s(s))_+\|_\infty\,ds
\ \ge\ c_1(S/2-S^\theta)S^{-q_*\theta}
-2\|\Pi_b\|_\infty-D\int_{S/2}^S |b'|\,ds ,
\tag{7}
\]

with \(c_1>0\) independent of \(S\). If \(q_*\theta<1\), finite total time variation of the centered rescaled pressure in the uniform spatial norm is incompatible with this concentration. A constant pressure shape is one example. The estimate uses two-sided velocity bounds on the chosen scale.

To prove (7), run the backward diffusion from \(0\) at \(S\) with drift \(-b(S-r)X_r-U(S-r,X_r)\) and covariance \(2I\). The velocity envelope bounds \(|X\cdot U|\le D\), so the second moment satisfies
\(\frac{d}{dr}\mathbb E|X_r|^2\le 6+2D-2m S^{-\theta}\mathbb E|X_r|^2\)
for \(0\le r\le S/2\). With \(h=S^\theta\), this puts at least half of its mass in a ball of radius \(C\sqrt h\) at every such time, with \(C\) independent of \(S\). Over each subinterval of diffusion time of length \(h\) the nonnegative coefficient of the linear drift has integral at most \(2M\). The transition bound below then gives \(\mathbb E|\Omega(S-r,X_r)|^2\ge c_1 h^{-q_*}\) for every \(h\le r\le S/2\), by conditioning at \(r-h\) and applying (2). Apply the stopped Itô inequality to (6), using the finite variation of \(b\) and boundedness of \(\Pi_b\).

For the transition bound, take an interval \([0,h]\) with \(h\ge2\) and a nonnegative drift coefficient \(b_0\) with \(\int_0^h b_0\le B\). Write

\[
a_{u,v}=e^{-\int_u^v b_0},\qquad v_{u,v}=2\int_u^v a_{r,v}^2\,dr .
\]

The linear diffusion starting at \(x\) has Gaussian transition with mean \(a_{u,v}x\) and variance \(v_{u,v}\) in each coordinate. The mean coefficient is bounded between \(e^{-B}\) and \(1\), and the variance is between \(2e^{-2B}(v-u)\) and \(2(v-u)\). If \(|x|\le C\sqrt h\) and the endpoint \(z\) lies in \(B_{2R}\), its endpoint density is at least \(c_2 h^{-3/2}\).

Now add a drift \(g(t,y)\) bounded in magnitude by \(D/(1+|y|)\). With \(Z_h\) the Girsanov weight, the perturbed density is the linear endpoint density times \(\mathbb E(Z_h\mid Y_h=z)\). In the linear bridge to \(z\), the Brownian differential gains a drift \(\sqrt2\,a_{t,h}(z-a_{t,h}Y_t)/v_{t,h}\). The bridge is Gaussian with scalar conditional variance \(v_{0,t}v_{t,h}/v_{0,h}\), comparable to \(t(h-t)/h\), and its conditional mean \(m_t\) obeys

\[
z-a_{t,h}m_t=\frac{v_{t,h}}{v_{0,h}}(z-a_{0,h}x).
\]

These formulas follow from Gaussian conditioning and the transition density transform. [Barczy and Kern, linear diffusion bridges](https://arxiv.org/abs/1011.0067)

The expectation of \((1+|Y_t|)^{-2}\) under this bridge is bounded by \(C_2/(1+\min(t,h-t))\). Indeed a centered Gaussian maximizes its integral against this radial decreasing weight, and in three dimensions its inverse-square moment scales as the inverse of the variance. Thus the quadratic-variation term in the conditional expectation of \(\log Z_h\) has magnitude \(O(D^2(1+\log h))\). When \(h-t\ge1\), the drift term from conditioning is bounded by \(C_3D/(h-t)\), since \(|z-a_{t,h}Y_t|/(1+|Y_t|)\le 2R+1\). For \(h-t<1\), the conditional mean formula and variance bound give \(\mathbb E|z-a_{t,h}Y_t|\le C_4\sqrt{h-t}\), making the final contribution integrable. The stochastic integral with respect to bridge Brownian motion has zero expectation. Its truncations converge in bridge \(L^2\) because the integrand is bounded, and the compensator uses the integrable bounds above. To identify the terminal log likelihood under conditioning, take a subsequence of truncations converging almost surely under the unconditioned law and disintegrate this full-measure event over endpoints. The bridge limit then agrees with the log likelihood for almost every endpoint. Therefore \(\mathbb E(\log Z_h\mid Y_h=z)\ge-C_5(1+\log h)\). Jensen's inequality yields the desired density lower bound \(c_3 h^{-q_*}\) on \(B_{2R}\) with \(q_*=3/2+C_5\), increasing \(C_5\) if necessary. All constants are uniform over the subintervals at issue.

For example, take \(\ell(t)=\sqrt{-t}\,[\log(1/(-t))]^{-p}\) with \(0<p\le1/2\). Writing \(z=\log(1/(-t))\), one may choose \(s=z^{2p+1}/(2p+1)\), and \(b=(1/2+p/z)z^{-2p}\) with \(\theta=2p/(2p+1)\). The bounds \(m,M\) can be chosen uniformly in this range of \(p\) for large \(s\), and \(b\) is decreasing there. At fixed envelope constants, sufficiently small positive \(p\) then gives \(q_*\theta<1\). This extends the pressure variation test to a family of logarithmically faster scales under the stated normalized bounds.

### A necessary amount of radial velocity

There is also a direct velocity test in the fixed-orientation similarity frame. Set \(g(y)=e^{-|y|^2/4}\), \(E_g(s)=\int g|U(s)|^2\), and \(D_g(s)=\int g|\nabla U(s)|^2\). With \(H=P+|U|^2/2\), the exact equation gives

\[
\frac12 E_g'(s)+D_g(s)+\frac12 E_g(s)
=-\frac12\int g H(s,y)\,y\cdot U(s,y)\,dy .
\]

The Gaussian derivative cancels the \(y/2\) transport in the diffusion pairing. The convection and pressure terms have the displayed weighted divergence pairing. The identity also holds in a rotating frame because the rotation generator is skew for the radial weight. Thus the radial component must pair with \(H\) to maintain the Gaussian energy against both positive linear terms.

For a singular solution with the pointwise Type I envelope, the lifespan bound and uniform spatial derivative bounds give \(E_g(s)\ge E_*>0\) at every sufficiently late slice. In detail, choose a point with \(|U|\ge c/2\) in \(B_{R_1}\) as in (2). A uniform Lipschitz bound \(D_1\) gives \(|U|\ge c/4\) on the ball of radius \(\min(1,c/(4(1+D_1)))\) about that point, furnishing \(E_*\). Let \(H_*>0\) bound \(\sup_s\|H(s)\sqrt g\|_2\) and let \(E^*=\sup_s E_g(s)\). Integration over an interval of length \(L\) yields

\[
\int_{s_0}^{s_0+L}\| (y\cdot U(s))\sqrt g\|_2\,ds
\ge \frac{E_* L-E^*}{H_*}.
\]

In particular a vanishing long-interval mean of the Gaussian radial velocity excludes blow-up in this Type I class. An exact nonzero rigidly rotating profile has phase-independent \(E_g\) and radial norm. Its Gaussian radial norm is at least \(E_*/H_*\) at each phase. For an approximately rotating profile with physical momentum residual \(F\) on the right of the equation, the weighted identity acquires the additional term \(\int gU\cdot F\). This gives a local balance test whose terms are insensitive to velocity repairs supported sufficiently far from the core. [Lifespan lower bound](#a-uniform-gap-from-axisymmetry)

#### Pressure-free radial vorticity equation

Write \(R=y\cdot U\), \(Z=y\cdot\Omega\), and \(D_U=\partial_s-\Delta+(y/2+U)\cdot\nabla\). Since \(\nabla\cdot\Omega=0\), \(\Delta Z=y\cdot\Delta\Omega\). Dotting the vorticity equation with \(y\) cancels the term \(U\cdot\Omega\) from differentiating the radial factor. This gives

\[
(D_U+1/2)Z=\Omega\cdot\nabla R=\operatorname{div}(R\Omega).
\tag{5e}
\]

In a rotating frame one replaces the spatial drift by \(y/2+V-Ay\). The extra first-order term from differentiating \(y\) cancels \(A\omega\). On a sphere of radius \(r\), regard the tangential velocity \(U_T(r\vartheta)\) as a field on the unit sphere. Its spherical divergence and scalar curl are

\[
\operatorname{div}_{S^2}U_T=-\partial_rR-R/r,
\qquad
\operatorname{curl}_{S^2}U_T=Z.
\]

The Hodge estimate on \(S^2\) controls the supremum of \(U_T\) by the sum of the supremum norms of the two right sides. For instance solve for the two mean-zero scalar potentials, use the \(W^{2,p}\) Laplace estimate for any \(p>2\), then bound their first derivatives by Sobolev embedding. The \(L^2\) version is \(2\|U_T\|_2^2\le\|\partial_r R+R/r\|_2^2+\|Z\|_2^2\), by the first nonzero spherical Laplace eigenvalue.

If \(\|U\|_\infty\le D\) and \(\|\Omega\|_\infty\le K\), the backward diffusion used in (4) satisfies \(\mathbb E_y|X_L|\le e^{-L/2}|y|+2D+\sqrt6\). The same estimate holds with a fixed skew linear drift. Using the damping in (5e) gives

\[
|Z(s,y)|\le K e^{-L/2}(e^{-L/2}|y|+2D+\sqrt6)
+\int_0^L e^{-v/2}\mathbb E_y|\Omega\cdot\nabla R|(s-v,X_v)\,dv .
\]

In particular, for an eternal bounded similarity evolution with bounded \(\nabla R\), one has \(\|Z\|_\infty\le2K\|\nabla R\|_\infty\). Since \(R(0)=0\) spatially and \(\|R/r\|_\infty\le\|\nabla R\|_\infty\), the spherical Hodge estimate gives \(\|U\|_\infty\le C(1+K)\|\nabla R\|_\infty\). This applies also to exact rotating profiles, and in particular excludes a nonzero profile tangent to every centered sphere.

There is a localized version under the temporal-only Type I bound at a first singularity. For each \(r>0\), there exist \(L,\delta>0\) such that every sufficiently late interval satisfies

\[
\int_{s_0}^{s_0+L}\int_{B_r}|y\cdot U(s,y)|\,dy\,ds\ge\delta.
\]

To see this, use the fixed-ball velocity concentration and derivative bounds from the temporal Type I pressure argument. Choose \(L\) so that \(C K e^{-L/2}(R_e+2D+\sqrt6)\) is smaller than the corresponding lower bound for \(\sup_{B_{R_e}}|U|\), with \(C\) the spherical Hodge constant. A sequence of translated similarity intervals with radial integral tending to zero has a locally smooth limit on the interval, after taking the original solutions on slightly longer time intervals for interior compactness. The limit is spatially analytic and \(R\) vanishes on \(B_r\) for each slice, so it vanishes everywhere. The representation of \(Z\) on this interval and the Hodge bound on spheres of radii at most \(R_e\) give the stated contradiction at the final slice. No pressure reconstruction enters this argument.

With Gaussian weight \(g\), multiplying (5e) by \(gZ\) gives another pressure-free identity,

\[
\frac12\frac{d}{ds}\int gZ^2+\int g|\nabla Z|^2+\frac12\int gZ^2
=\frac14\int gR Z^2-\int gR\Omega\cdot\nabla Z.
\]

The last term uses the divergence form in (5e). Its Gaussian derivative contributes \(\tfrac12\int gR Z^2\), and the advection term on the left contributes \(\tfrac14\int gR Z^2\). This provides another finite-radius test for a candidate core, controlled by the radial component and the weighted vorticity without a choice of pressure.

For a similarity solution periodic up to rotation, this identity bounds the radial vorticity in terms of the radial velocity alone. Use space-time integrals over a full period, and write \(E=\int gZ^2\), \(D_Z=\int g|\nabla Z|^2\), \(B=\int g|\Delta R|^2\), and \(M=\|R\|_\infty\). The spherical divergence and scalar curl of the tangential vorticity are \(-\partial_r Z-Z/r\) and \(-\Delta R\), since \(y\cdot\operatorname{curl}\Omega=-y\cdot\Delta U=-\Delta R\). The same spherical Hodge inequality and three-dimensional Hardy applied to \(\sqrt g Z\) give

\[
\begin{aligned}
\int g |\Omega|^2
&\le D_Z+2\int g Z^2/|y|^2+\tfrac12 B
\le 9 D_Z+6E+\tfrac12 B .
\end{aligned}
\]

In the last step \(\int |\nabla(\sqrt g Z)|^2=D_Z+\tfrac34E-\tfrac1{16}\int g |y|^2Z^2\). The time derivative integrates to zero over a period. For \(X=D_Z+E/2\), the Gaussian vorticity identity yields

\[
(1-M/2-\sqrt{12}M)X\le M\sqrt{XB/2}.
\]

In particular, \(M\le1/8\) gives \(D_Z+E/2\le2M^2B\). Thus in the small radial-amplitude regime the part of the velocity determined by radial vorticity is controlled by the Laplacian of the radial velocity, with a coefficient quadratic in the amplitude for squared norms. The remaining radial velocity equation still needs an independent estimate.

#### A bounded ancient tangential flow vanishes

There is a physical-variable consequence that uses no Type I bound. Let \(v(t,x)\) be a smooth bounded ancient Navier–Stokes flow, \(t<0\), satisfying \(x\cdot v=0\) about one fixed center, taken as zero. Set \(G_t(x)=(4\pi(-t))^{-3/2}\exp(-|x|^2/(4(-t)))\) and \(E(t)=\int G_t|v|^2\). Since \((\partial_t+\Delta)G_t=0\), the local energy identity and tangency give

\[
E'(t)=-2\int G_t|\nabla v|^2.
\]

One can insert radial cutoffs first. Both pressure and transport fluxes vanish on every radial test, and the diffusion cutoff errors vanish by boundedness of \(v\). Put \(\tau=-t\) and \(R=x\cdot v\). An integration by parts using incompressibility gives the Gaussian mean exactly:

\[
\int G_t v=\frac1{2\tau}\int G_t xR .
\]

Tangency makes this mean zero. The Gaussian Poincaré constant is \(2\tau\), so \(\int G_t|\nabla v|^2\ge E(t)/(2\tau)\). Hence \(E'(t)\le-E(t)/\tau\) and \(E(t_0)\le E(t_1)(-t_0)/(-t_1)\) for \(t_1<t_0<0\). Sending \(t_1\to-\infty\) and using boundedness excludes positive energy at any slice. This also gives a quantitative estimate on a finite backward window.

The Gaussian mean formula yields a pressure-work inequality for a general smooth bounded flow. Applying Cauchy–Schwarz along any unit direction and using its Gaussian second moment \(2\tau\) gives \(|\int G_t v|^2\le(2\tau)^{-1}\int G_tR^2\). Substitution in the local energy identity and Poincaré inequality gives

\[
E'(t)+\frac{E(t)}{\tau}
\le\frac1{2\tau^2}\int G_tR^2
-\frac1\tau\int G_t\bigl(P+|v|^2/2\bigr)R .
\]

In the last pairing a spatial constant added to pressure cancels since \(\int G_tR=0\). This isolates the radial flux and its pressure correlation as the two errors in the tangential estimate.

The exact tangential estimate gives a finite-window test at velocity record times without assuming Type I. Let \(M_j=\sup_{t\le t_j}\|u(t)\|_\infty\to\infty\) with \(|u(t_j,x_j)|\ge M_j/2\). For centers \(c_j\) with \(|M_j(x_j-c_j)|\le C_0\), define \(v_j(\sigma,y)=M_j^{-1}u(t_j+\sigma/M_j^2,c_j+y/M_j)\). Bounded-data smoothing gives local compactness through the record slice, and the limit has \(|v(0,y_*)|\ge1/2\) at some \(|y_*|\le C_0\). The uniform spatial gradient bound supplies a positive lower bound \(E_*\) for its energy against \(G_{-1}\) at the record slice. Choose \(L\) so \(1/(1+L)<E_*\). On any fixed observation ball, \(y\cdot v_j\) cannot tend to zero in spacetime distributions on \((-L,0)\). Otherwise the limit is tangent there, and spatial analyticity extends tangency from that ball to every sphere at each time in the interval. Apply the finite-window energy estimate with the backward Gaussian centered at time \(1\), so its width parameters at the two ends are \(1+L\) and \(1\). The resulting upper bound contradicts \(E_*\). In particular the integrals of \(|y\cdot v_j|\) over this window and the observation ball are bounded away from zero for all large \(j\).

Finally, in physical variables about a fixed center, put \(R=x\cdot u\) and \(Z=x\cdot\operatorname{curl}u\). The same calculation gives \((\partial_t-\Delta+u\cdot\nabla)Z=\omega\cdot\nabla R\) without the similarity damping. For a Schwartz datum, \(Z(0)\) is bounded. On each smooth interval, the backward heat diffusion bounds \(\|Z(t)\|_\infty\) by \(\|Z(0)\|_\infty+\int_0^t\|\omega\cdot\nabla R\|_\infty\). The diffusion formula is justified by the linear spatial growth of \(Z\) and bounded drift on compact smooth intervals. The spherical Hodge estimate then bounds \(\|u(t)\|_\infty\) by a constant times the same quantity plus \(\|\nabla R(t)\|_\infty\). Uniform control of the latter norm and integrability of the displayed stretching component are sufficient for continuation, without a pressure assumption.

## Applying the test to numerical data

Suppose \(a_-,a_+\) enclose the candidate's \(L^3\) norm on the shell, and a certified bound \(\delta\) controls \(\|\nabla(W-\overline W)\|_2\) at that phase. With \(S_3\) any valid three-dimensional homogeneous Sobolev constant, Hölder's inequality bounds the local \(L^3\) error by

\[
b = S_3\delta\bigl[4\pi(\lambda^3-1)r^3/3\bigr]^{1/6}.
\]

Write \(e\) for the explicit right-hand side of (1). Then \(A\) belongs to

\[
\left[\max\!\bigl(0,\max(0,a_--b)^3-e\bigr),\ (a_++b)^3+e\right].
\]

The intervals from every tested radius and phase must intersect. An empty intersection refutes the joint verified bounds. The tail error falls as \(r^{-2}\), while the error obtained from the global \(\dot H^1\) bound grows as \(r^{1/2}\) before cubing. A validated period range should be propagated through both error terms and the shell integral. Figure 4 of the preprint gives upper-envelope plots, which supply neither the shell integrals nor enclosures for them.

## Energy after subtracting the terminal tail

The energy lost to viscosity before the terminal time can be recovered from two spatial integrals of the profile. Define

\[
E(s)=\int_{\mathbb R^3}\bigl(|W(s,y)|^2-|H_s(y)|^2\bigr)\,dy,
\qquad D(s)=\int_{\mathbb R^3}|\nabla W(s,y)|_{\mathrm F}^2\,dy,
\]

where the derivative in the energy identity uses the Frobenius norm. Near zero the integrand of \(E\) is bounded in absolute value by \(C^2/|y|^2\). At infinity the terminal-trace estimate improves this to \(2CM/|y|^4\). The difference is therefore integrable uniformly in phase. For every phase,

\[
E(s)=2\int_0^\infty e^{-v/2}D(s+v)\,dv
=\frac{2}{1-\lambda^{-1}}\int_0^S e^{-v/2}D(s+v)\,dv.
\tag{3}
\]

In particular \(E(s)>0\) for a nonzero profile, and \(\int_0^S E(s)\,ds=4\int_0^S D(s)\,ds\).

The same bounds give a quick rejection test using only decay constants and the mean of \(D\). At any radius \(R>0\), the positive contribution to \(E\) from the inner ball is at most \(4\pi C^2 R\), and the absolute tail is at most \(8\pi CM/R\). Taking \(R=\sqrt{2M/C}\) and averaging (3) yields

\[
\frac{1}{S}\int_0^S D(s)\,ds\le 2\pi C^2\sqrt{2M/C}.
\]

To prove (3), use the pressure gauge from the endpoint argument and write \(a=\sqrt{-t}\). The physical energy difference

\[
F(t)=\int_{\mathbb R^3}\bigl(|u(t,x)|^2-|U_*(x)|^2\bigr)\,dx
=aE(-\log(-t))
\]

tends to zero as \(t\uparrow 0\). On a ball of radius \(L\), the classical energy balance has boundary flux \(\partial_n |u|^2-(|u|^2+2p)u\cdot n\). The bounds on velocity, gradient and pressure make its integral \(O(L^{-1})\), uniformly in \(t<0\). Integrate this balance between two negative times and take \(L\to\infty\), subtracting the same trace energy at both endpoints. Then \(F(t_2)-F(t_1)=-2\int_{t_1}^{t_2}\|\nabla u(t)\|_2^2\,dt\). The dissipation up to time zero is finite since \(\|\nabla u\|_2^2=a^{-1}D(-\log(-t))\) and \(D\) is uniformly bounded. Letting \(t_2\uparrow0\) and changing variables gives the first equality in (3). Orthogonal covariance gives \(D(s+S)=D(s)\), so the integral is a geometric sum over periods and its phase average is four times the mean of \(D\).

For a numerical test, put \(B_R(s)=\int_{|y|<R}|W(s,y)|^2\,dy\). The terminal discrete scaling makes \(\int_{B_{\lambda R}}|H_s|^2=\lambda\int_{B_R}|H_s|^2\), even if the scale change also rotates the profile. Thus

\[
\left|\frac{\lambda B_R(s)-B_{\lambda R}(s)}{\lambda-1}
-\frac{2}{1-\lambda^{-1}}\int_0^S e^{-v/2}D(s+v)\,dv\right|
\le \frac{8\pi CM}{R}(1+\lambda^{-1}).
\tag{4}
\]

Indeed, after the trace cancels, the first term is the integral of the energy difference in the inner ball minus its integral in the shell divided by \(\lambda-1\). The discarded exterior tail contributes at most \(8\pi CM/R\). The shell contributes at most \(8\pi CM(1-\lambda^{-1})/[R(\lambda-1)]\).

To use a candidate \(\overline W\), enclose its \(L^2\) norm separately on the inner ball and the shell. The error in each norm on a set \(A\) is at most \(S_3\delta |A|^{1/3}\) if the homogeneous \(H^1\) error is at most \(\delta\). Squaring the resulting intervals bounds the first term of (4). Separately, the reverse triangle inequality encloses \(\sqrt{D(s)}\) within \(\delta\) of \(\|\nabla\overline W(s)\|_2\). A rigorous period integral of its squared bounds encloses the second term. The two enclosures must agree to within the displayed tolerance. This test uses only the candidate, decay constants and a validated error. Its phase-average version needs an unweighted period integral instead of the exponential weight.

## A small-amplitude exclusion

Any nonzero profile in this class also satisfies

\[
\frac1S\int_0^S\|W(s)\|_\infty^2\,ds\ge 1.
\]

To see this, put \(\Omega=\operatorname{curl} W\), \(Z=\|\Omega\|_2^2\), \(D=\|\nabla\Omega\|_2^2\), and \(a_s=\|W(s)\|_\infty\). Curling the profile equation introduces the drift \((y/2+W)\cdot\nabla\Omega\) and the linear term \(\Omega\). Pair the vorticity equation with \(\Omega\) and integrate. The drift contributes \(-3Z/4\) and the vortex stretching term is \(\int \Omega\cdot(\Omega\cdot\nabla)W=-\int W\cdot(\Omega\cdot\nabla)\Omega\). These integrations by parts follow by radial cutoffs and the assumed decay of \(W,\nabla W,\nabla^2W\). Hence \(Z\) is locally absolutely continuous and

\[
Z'\le -2D-\tfrac12 Z+2a_s\sqrt{ZD}\le \tfrac12(a_s^2-1)Z.
\]

If \(Z=0\) at any phase, the differential inequality forces it to vanish forward, and rotation-periodicity forces it to vanish everywhere. A curl-free and divergence-free field on \(\mathbb R^3\) that tends to zero is harmonic and is identically zero. For a nonzero profile one can therefore integrate the bound for \((\log Z)'\) over a period. This excludes a small-amplitude branch, while allowing a large-amplitude periodic orbit.

## A continuation test from the Lamb vector

Let \(u\) be a nonzero smooth whole-space solution of the unforced equation at viscosity one, with finite Sobolev norms on compact subintervals of its smooth lifespan. Put \(Y=\|\nabla u\|_2=\|\operatorname{curl}u\|_2\), \(L=(\operatorname{curl}u)\times u\), and define the following rates where \(Y>0\):

\[
d=\frac{\|\Delta u\|_2}{Y},\qquad
h=\frac{\langle\Delta u,L\rangle}{Y\|\Delta u\|_2},\qquad
q=\frac{\|L\|_2}{Y}.
\]

For a nonzero finite-energy velocity these denominators cannot vanish. If the velocity is zero at a time, smooth uniqueness gives zero thereafter. Pair the rotational-form momentum equation with \(-\Delta u\). Its pressure term vanishes since \(\Delta u\) is solenoidal. Completing the square gives the exact identity

\[
4(\log Y)'=q^2-4(d-h/2)^2-(q^2-h^2).
\]

Both subtracted terms are nonnegative. The first measures the difference between the actual diffusion rate and the rate maximizing instantaneous growth at the observed alignment. The second measures the loss due to the component of the Lamb vector orthogonal to \(\Delta u\), including its gradient component. The quantity \(q^2\) is the enstrophy-weighted average of the squared velocity perpendicular to the vorticity. It is bounded by \(\|u\|_\infty^2\).

Leray's lower bound at a first finite breakdown time \(T\) gives \(Y(t)\ge c(T-t)^{-1/4}\). Consequently, for each fixed \(a<T\) in the smooth lifespan,

\[
\liminf_{t\uparrow T}\frac{\int_a^t [q^2-4(d-h/2)^2-(q^2-h^2)]\,d\tau}
 {\log((T-a)/(T-t))}\ \ge 1.
\]

This follows by integrating the identity and using that the additive constant \(4\log(c/Y(a)) - \log(T-a)\) disappears after division by the diverging logarithm. Thus a strict bound below one for the lower limit excludes a first singular time, including when applied with the larger integrand \(q^2\). A uniform bound on \(\|u\|_\infty\) implies this criterion and recovers the velocity continuation step of Left to Solve's H1. Unconditional control of the logarithmic average is open. [Leray rate in Robinson–Sadowski–Silva](https://repositorio.unesp.br/entities/publication/8b10c2fa-096d-40a1-90a6-0f1e28435139) · [Left to Solve H1](https://lefttosolve.com/p/NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1)

### The energy equality allows terminal critical concentration

Even the exact kinetic energy equality and the pointwise Type I envelope together allow the \(L^3\) norm to diverge along every terminal sequence of smooth solenoidal fields. The following comparison family tests attempts to deduce the endpoint hypothesis in H2 from those bounds. Fix a smooth radial cutoff \(\chi\) equal to one for \(r\le1\) and zero for \(r\ge2\). For \(\epsilon>0\), set

\[
v_\epsilon(x)=f_\epsilon(r)Jx,
\qquad f_\epsilon(r)=\frac{\chi(r)}{\epsilon^2+r^2},
\qquad Jx=(-x_2,x_1,0).
\]

Antisymmetry of \(J\) gives zero divergence. Write \(E(\epsilon)=\|v_\epsilon\|_2^2\), let \(A=8\pi/3\), and set \(E(0)=A\int_0^2\chi(r)^2\,dr>0\). Spherical integration gives \(E(\epsilon)=A\int_0^2r^4 f_\epsilon^2\,dr\), which converges to \(E(0)\). For the gradient norm, the angular integrals of the term from \(f_\epsilon J\) and the mixed derivative term cancel after radial integration by parts. Indeed their radial sum is \(3A r^2 f_\epsilon^2+2A r^3 f_\epsilon f'_\epsilon=A(r^3 f_\epsilon^2)'\). Hence

\[
D(\epsilon)=\|\nabla v_\epsilon\|_2^2=A\int_0^2 r^4(f'_\epsilon)^2\,dr,
\qquad
\lim_{\epsilon\downarrow0}\epsilon D(\epsilon)=4A\int_0^\infty\frac{s^6}{(1+s^2)^4}\,ds=\frac{5\pi^2}{3}.
\]

The cutoff derivative is supported where \(r\ge1\) and contributes a bounded error before multiplication by \(\epsilon\). The cubic mass is \((3\pi^2/4)\int_0^2 |\chi(r)|^3 r^5/(\epsilon^2+r^2)^3\,dr\). Between \(\epsilon\) and one this differs from the integral of \(1/r\) by a bounded amount, and the two complementary intervals contribute bounded amounts. Thus it equals \((3\pi^2/4)\log(1/\epsilon)+O(1)\).

Choose \(b>0\) and put \(a(\epsilon)^2=(E(0)+b\epsilon)/E(\epsilon)\), so that \(a(\epsilon)\to1\). Define the decreasing scale \(\epsilon(t)\) by

\[
T-t=\frac b{2\nu}\int_0^{\epsilon(t)}\frac{d\eta}{a(\eta)^2D(\eta)}.
\]

For each fixed positive starting scale this gives a smooth compactly supported path \(u(t,x)=a(\epsilon(t))v_{\epsilon(t)}(x)\) up to \(T\). It has the exact equality \(\frac{d}{dt}\|u\|_2^2=-2\nu\|\nabla u\|_2^2\). Since \(\epsilon(t)\asymp\sqrt{T-t}\), direct differentiation of the field gives \(|u|\lesssim (r+\sqrt{T-t})^{-1}\) and \(|\nabla u|\lesssim(r+\sqrt{T-t})^{-2}\). Its \(L^3\) mass still grows as \((3\pi^2/8)\log(1/(T-t))+O(1)\). For the bounded remainder, differentiating the energy integral gives \(E'(\epsilon)=O(1)\), hence \(a(\epsilon)=1+O(\epsilon)\). This path satisfies the global energy equality by its choice of time and amplitude. The Navier–Stokes momentum equations would supply additional constraints that this construction does not impose. [Left to Solve H2 terminal-sequence proposal](https://github.com/lefttosolve2/open-math-agents/pull/113966)

### The same energy comparison allows an oscillating pressure shape

Rotate this comparison field in space and vector values by angle \(s=-\log(T-t)\) about the second coordinate axis. Its energy, dissipation, spatial envelopes and compact support are preserved at every time. In rescaled variables its axis \(q(s)\) takes the values \(e_3\) and \(e_1\) along two sequences tending to infinite \(s\). The time definition and \(\epsilon D(\epsilon)\to d=5\pi^2/3\) give \(\epsilon/\sqrt{T-t}\to\kappa=\sqrt{4\nu d/b}\). Along each sequence the rescaled velocities tend locally uniformly to \(W_q(y)=f(|y|)q\times y\), where \(f(r)=(\kappa^2+r^2)^{-1}\).

Assign the pressure of each comparison slice by the actual quadratic stress formula \(R_iR_j(U_iU_j)\). On either sequence its stress converges strongly in \(L^2\) by the bound \(C(1+|y|)^{-2}\) and dominated convergence. The corresponding rescaled pressures therefore converge in \(L^2\) to the pressure of \(W_q\). These two limits differ. For a swirl with axis \(q\), \((W_q\cdot\nabla)W_q=f^2((q\cdot y)q-y)\), so its centered pressure obeys

\[
\Delta P_q=2f^2+\frac{(f^2)'(r)}r\bigl(r^2-(q\cdot y)^2\bigr).
\]

At \(y=e_1\) the right side differs for \(q=e_1\) and \(q=e_3\). Thus even with the canonical stress pressure, the energy equality and pointwise Type I bounds allow a pressure with distinct distributional limits along late sequences. A proof of pressure convergence for a Navier–Stokes solution must use more of its evolution equation. [Pressure convergence criterion](#pressure-approaching-a-fixed-shape)

### Both exact balances allow terminal critical concentration

There is a smooth solenoidal whole-space path, with compact support at each time before zero, satisfying both the kinetic energy and the enstrophy identities of unforced Navier–Stokes. It obeys the pointwise Type I velocity envelope and its \(L^3\) norm diverges along every sequence approaching zero. The construction uses scalar identities and serves as a comparison path for estimates based on those identities.

First choose two compactly supported solenoidal fields \(V_1,V_2\) with disjoint supports and positive stretching integrals
\[
T_i=\int \Delta V_i\cdot(V_i\cdot\nabla)V_i\,dy .
\]
A compact example with \(T_i>0\) is obtained by cutting off the periodic vector potential \((0,\sin y_1-\sin(y_1+y_2),-\cos y_2)\) on a large cube and taking its curl. In the cube the resulting field is \((\sin y_2,0,\cos y_1-\cos(y_1+y_2))\). The periodic mean of \(\Delta V_i\cdot(V_i\cdot\nabla)V_i\) is \(1/4\), by expanding the two cross terms in the third component. Choose cube sides containing integer numbers of periods. A cutoff equal to one there and zero outside the surrounding layer of width one contributes \(O(R^2)\) to that integral on a cube of size \(R\), since all derivatives used in the integrand are uniformly bounded. The interior contributes order \(R^3\). Dilate and translate two copies so their supports are disjoint and their constants \(E_i=\|V_i\|_2^2\), \(D_i=\|\nabla V_i\|_2^2\), \(Z_i=\|\Delta V_i\|_2^2\) obey \(D_1/E_1<1/4<D_2/E_2\). The ratios vary as the inverse squared dilation lengths and the sign of stretching is preserved.

Choose a smooth radial inner cutoff \(\chi_{\rm in}\) that is zero on a ball containing both supports and one outside a larger fixed ball. Choose a smooth radial outer cutoff \(\chi_{\rm out}\) that is one on the unit ball and compactly supported. For \(s=-\log(-t)\), the prescribed far field in similarity variables is
\[
V_{\rm tail}(s,y)
=\mu\chi_{\rm in}(|y|)\chi_{\rm out}(e^{-s/2}|y|)
  \frac{q\times y}{|y|^2},
\qquad |q|=1,
\]
where \(\mu>0\) is sufficiently small. It is smooth and solenoidal. Its stretching is zero, since its vector Laplacian is azimuthal and its convection is meridional. Write \(E_{\rm tail},D_{\rm tail},Z_{\rm tail}\) for its energy, gradient square and Laplacian square. For \(s\) large, \(E_{\rm tail}=\mu^2(c_1 e^{s/2}-c_2)\) exactly, by radial integration and the disjoint transition regions of the two cutoffs. The operator \(\partial_s-1/2\) cancels the growing term. Replacing the outer cutoff by one changes \(D_{\rm tail}\) and \(Z_{\rm tail}\) by constants times \(\mu^2e^{-s/2}\) and \(\mu^2e^{-3s/2}\), respectively. This follows by dilation in the region where the outer cutoff differs from one, since the velocity without cutoffs is homogeneous of degree \(-1\). Both statements hold with \(s\)-derivatives there. Hence the two residuals
\[
e_{\rm tail}=E_{\rm tail}'-\tfrac12E_{\rm tail}+2D_{\rm tail},
\qquad
n_{\rm tail}=D_{\rm tail}'+\tfrac12D_{\rm tail}+2Z_{\rm tail}
\]
approach constants of size \(O(\mu^2)\) with errors \(O(\mu^2 e^{-s/2})\).

Take \(U(s)=\sqrt{X_1(s)}\,V_1+\sqrt{X_2(s)}\,V_2+V_{\rm tail}(s)\) with \(X_i>0\), and define \(u(t,x)=(-t)^{-1/2}U(s,x/\sqrt{-t})\). The supports are disjoint, so all the energy, enstrophy, Laplacian and stretching terms add. After multiplying the physical identities by their similarity scale factors, the two exact balances reduce to
\[
\begin{aligned}
&\sum_i E_i X_i'+\sum_i (2D_i-E_i/2)X_i+e_{\rm tail}(s)=0,\\
&\sum_i D_i X_i'+\sum_i (D_i/2+2Z_i)X_i-2\sum_i T_iX_i^{3/2}+n_{\rm tail}(s)=0 .
\end{aligned}
\]
The matrix of the derivatives is invertible by the unequal ratios \(D_i/E_i\).

Put \(a_i=2D_i-E_i/2\), \(b_i=D_i/2+2Z_i\), and \(v=(a_2,-a_1)>0\). With \(\mu=0\), the stationary solution is \(X_i=\xi v_i\), where \(\sqrt{\xi}=(\sum_i b_i v_i)/(2\sum_i T_i v_i^{3/2})\). The Jacobian of the two stationary equations is invertible there. The first row annihilates \(v\) and is nonzero, and the derivative of the second along \(v\) is \(-\tfrac12\sum_i b_i v_i\ne0\). The implicit function theorem then gives a positive equilibrium \(X_*(\mu)\) for the equations in which the two tail residuals are replaced by their limits.

The actual nonautonomous system has a trajectory tending to this equilibrium. In detail, for \(x=X-X_*\) it has the form \(x'=Ax+N(x)+g(s)\), where \(N(x)=O(|x|^2)\) is smooth and \(g(s)=O(e^{-s/2})\). Choose \(0<\beta<1/2\) with no eigenvalue of \(A\) on the line \(\operatorname{Re}z=-\beta\). Split into the spectral projections \(P_-,P_+\) on the two sides of that line. For \(h=N(x)+g\), the map
\[
x(s)=\int_S^s e^{A(s-r)}P_-h(r)\,dr-\int_s^\infty e^{A(s-r)}P_+h(r)\,dr
\]
is a contraction on a sufficiently small ball in the norm \(\sup_{s\ge S}e^{\beta(s-S)}|x(s)|\), for \(S\) large. The two convolution operators are bounded in this norm by the spectral gaps, and \(g\) has arbitrarily small norm as \(S\to\infty\). The smooth fixed point gives \(X_i(s)>0\) on \([S,\infty)\).

The far field has reciprocal-distance velocity over a radial range with logarithmic length \(s/2+O(1)\). Its contribution to \(\|u(t)\|_3^3=\|U(s)\|_3^3\) is \(c\mu^3 s+O(1)\) with \(c>0\), by integration with the weight \(dr/r\). The two compact cores and the far field together give \(|U(s,y)|\le C/(1+|y|)\), hence the pointwise Type I envelope for the physical path. Its energy and enstrophy satisfy the exact identities by the two scalar equations. A time translation places its smooth compactly supported initial slice at time zero. This demonstrates that those two identities and the pointwise envelope alone do not imply even a bounded terminal sequence in the critical \(L^3\) norm.

Both identities also allow persistent oscillation of the canonical pressure shape. Rotate the entire field \(U(s)\) by a rotation depending smoothly on \(s\), cycling between the identity and a rotation sending \(q\) to a perpendicular axis. Each term in the two balances is invariant under simultaneous spatial and component rotations. Hence the rotated path still satisfies both identities, including the time derivatives of their rotation-invariant norms. The stresses converge in \(L^2\) along either fixed-rotation subsequence by dominated convergence with the reciprocal-distance envelope. Their canonical pressures converge in \(L^2\) by the double Riesz formula, and uniform local gradient bounds permit centering by the value at zero. In the exterior of the compact cores and inner transition, the limiting pressure source in the unrotated field is

\[
\operatorname{div}((U_*\cdot\nabla)U_*)
=\mu^2\left(2|y|^{-4}-4(q\cdot y)^2|y|^{-6}\right).
\]

This follows from \((U_*\cdot\nabla)U_*=\mu^2\big((q\cdot y)q-y\big)|y|^{-4}\) there. The two pressure limits differ because their Poisson sources differ on this exterior. Thus the pressure-convergence route also requires information beyond the two scalar balances.

The path can satisfy the exact helicity identity as well. Make each compact core a pair of disjoint copies related by reflection in the plane perpendicular to \(q\). A reflected vector field is defined by \(V^R(y)=R V(R^{-1}y)\) for the reflecting matrix \(R\). Its energy, gradient square, Laplacian square and stretching have the same values as for \(V\), so forming the pairs preserves all the sign and ratio conditions of the construction. The tail has this reflection symmetry too, since \(Rq=-q\) and \(\det R=-1\). The helicity \(\int U\cdot\operatorname{curl}U\) and its viscous pairing \(\int \operatorname{curl}U\cdot\operatorname{curl}\operatorname{curl}U\) are odd under reflection and vanish exactly. The same two integrals vanish after a time-dependent proper rotation. The scalar constraints therefore allow pressure oscillation and terminal critical concentration even with all three balances imposed.

#### An analytic comparison path with the same properties

The compact support of the slices can be replaced by Schwartz decay and spatial analyticity, with a uniform analytic radius in similarity variables. Convolve the two compact cores with a fixed sufficiently narrow Gaussian to give solenoidal analytic Schwartz fields \(V_i^\epsilon\). They can retain the common reflection symmetry. Use the analytic far field

\[
W(s,y)=\mu\frac{q\times y}{1+|y|^2}\exp(-e^{-s}|y|^2).
\]

This is solenoidal, preserves the same reflection, and is a Schwartz field at every finite \(s\). It is uniformly bounded with the reciprocal-distance weight in a fixed smaller complex tube, since the real part of \(1+y\cdot y\) stays positive there. The Gaussian-smoothed cores have the same property on each fixed tube.

For \(U(s,a)=\sum_i a_i V_i^\epsilon+W(s)\), write \(E,D,Z,T\) for its energy, gradient square, Laplacian square and stretching. Regard \(s,a\) as independent in these functions. The derivative matrix of the exact two balance equations for \(a(s)\) has rows \(\partial_a E,\partial_a D\). The other terms are
\((\partial_s-\tfrac12)E+2D\) and \((\partial_s+\tfrac12)D+2Z-2T\).
These rows and terms have finite limits, with exponentially small errors locally uniformly in \(a\) and its first derivatives. For the only divergent component, the pure tail energy has radial factor

\[
\frac{r^4}{(1+r^2)^2} e^{-2e^{-s}r^2}
=\left(1-\frac{2r^2+1}{(1+r^2)^2}\right)e^{-2e^{-s}r^2}.
\]

The term against \(1\) integrates to a constant times \(e^{s/2}\) and is killed by \(\partial_s-1/2\). The remaining integral and its time derivative converge to their limits with errors \(O(e^{-s/2})\), by splitting at \(r=e^{s/2}\) and using decay \(O((1+r)^{-2})\) of the rational factor. For the gradient and Laplacian terms, the tail without the Gaussian has derivatives of order \(j\) bounded by \(C(1+r)^{-1-j}\). Derivatives of the Gaussian and the estimate \(|1-\exp(-e^{-s}r^2)|\le\min(e^{-s}r^2,1)\) give convergence in the homogeneous first and second Sobolev norms at rate \(O(e^{-s/4})\). The spatial gradient of \(\partial_s W\) has this same rate. The pure tail stretching is zero, and the mixed terms involving the cores converge exponentially by Schwartz decay. These estimates also give the uniform first-derivative bounds in the amplitude variables, since the mixed terms are polynomial in \(a\).

At \((\epsilon,\mu)=(0,0)\) the limiting two equations reduce to the disjoint core construction, with \(X_i=a_i^2\), so they have a positive nondegenerate stationary solution. The derivative matrix for the time derivatives is invertible there as well. Gaussian smoothing converges to the cores in all the norms of the finite coefficients. The implicit function theorem and the preceding terminal contraction therefore supply \(a_i(s)\) approaching a positive equilibrium for small \(\epsilon,\mu\). In the contraction argument choose the decay exponent below \(1/4\); the fading perturbation and its amplitude derivative have rate \(O(e^{-s/4})\).

The smoothed cores have bounded \(L^3\) norm, while \(\|W(s)\|_3^3\) grows linearly in \(s\) from the region \(1\ll |y|\ll e^{s/2}\). The triangle inequality gives critical divergence of the combined path. Its reflection still gives the exact helicity identity. The fixed-rotation subsequences of the canonical stress pressure still give distinct pressure sources. At large radius the limiting swirl is \(\mu(q\times y)/|y|^2+O(|y|^{-3})\) with differentiated bounds, and the Schwartz cores do not change its leading anisotropic source of order \(|y|^{-4}\). Thus uniform spatial analyticity on the similarity scale and Schwartz initial data can be imposed on this comparison path as well.

### The enstrophy balance for periodic profiles

The enstrophy pairing gives an independent scalar equation for any exact periodic similarity profile. Write \(W(s,y)=(A/\Lambda)V(s,y/\Lambda)\), \(Y_0=\|\nabla V\|_2\), \(Z_0=\|\Delta V\|_2\), and \(T_0=\langle\Delta V, (\operatorname{curl}V)\times V\rangle\). The similarity transport term contributes \(Y_0^2/4\) to the gradient pairing, by integration by parts in dimension three. Under the bounds \(|\nabla^k V|=O((1+|x|)^{-1-k})\) the boundary error tends to zero. At each phase one obtains

\[
\Lambda^2\left(\tfrac12 (Y_0^2)' +\tfrac14 Y_0^2\right)+Z_0^2-A T_0=0.
\]

In particular a fixed nonzero shape can satisfy the averaged equation at only one squared length, \(4(A\overline{T_0}-\overline{Z_0^2})/\overline{Y_0^2}\), which must be positive. For an approximate shape and projected physical residual \(F\), Cauchy–Schwarz against \(-\Delta W\) bounds

\[
\|F\|_{L^2_{s,y}}\ \ge\ \frac{|A|}{\lambda^{3/4}}
\frac{|\lambda\overline{Y_0^2}/4+\overline{Z_0^2}-A\overline{T_0}|}{\sqrt{\overline{Z_0^2}}},
\qquad \lambda=\Lambda^2,
\]

where phase measure is normalized over the period. This pressure-independent lower bound can guide the fit alongside the ordinary projected norm. The enstrophy pairing uses only derivatives of the profile and remains finite for the reciprocal-distance tail.

## A directional threshold on the high-vorticity set

The vorticity multiplier in Bouzekri's Theorem 1 gives a directional refinement for the unforced equation. Write \(q=|\omega|\) with \(\omega=\operatorname{curl}u\). At a point with \(q>0\), let \(u_\parallel,u_\perp\) be the components parallel and perpendicular to \(\omega\). In the integrated enstrophy identity the bound is

\[
\frac12\frac{d}{dt}\|\nabla u\|_2^2
\le \int_{\mathbb R^3}q^2
\left(\frac{|u_\parallel|^2+6|u_\perp|^2}{8\nu}
-\frac{q}{\sqrt3}\right)dx.
\]

To see the coefficients, put \(L=\omega\times u\) and add \(\mu q u/\nu\) to \(\Delta u\) in its pairing with \(L\). Orthogonality leaves the pairing unchanged. Young's inequality with parameter \(\delta\nu\) gives \(\delta\nu\|\Delta u+\mu q u/\nu\|_2^2/2+\|L\|_2^2/(2\delta\nu)\). Integration by parts gives \(\langle q u,\Delta u\rangle=-\int q^3+\langle\nabla q,L\rangle\). Kato's bound and the divergence-free identity give \(\|\nabla q\|_2\le\|\Delta u\|_2\). With \(\delta=4/3\), \(\mu=\sqrt3/4\), and \(a=1/\sqrt3\), bound \(\delta\mu|\langle\nabla q,L\rangle|\) by \(\delta\mu a\nu\|\Delta u\|_2^2+\delta\mu\|L\|_2^2/(4a\nu)\). The dissipation then cancels. The remaining coefficients are \(1/8\) on \(q^2|u|^2/\nu\) and \(5/8\) on \(|L|^2/\nu\).

If \(|u_\parallel|^2+6|u_\perp|^2\le 8\nu q/\sqrt3\) wherever \(q>M(t)\), that region has a nonpositive contribution. On the complementary region, Hölder and the \(L^{10/3}\) interpolation inequality bound \(\int_{q\le M}q^2|u|^2\) by a constant times \(M^{6/5}\|u_0\|_2^{4/5}\|\nabla u\|_2^2\). Thus the same hypothesis \(M^{6/5}\in L^1_t\) suffices for continuation. The remaining obstacle is a dynamical bound on the directional quantity for general data. [Bouzekri, Theorem 1](https://arxiv.org/html/2611.31565v1#S3.SS1)

For an exact periodic profile at viscosity one, the same calculation gives a necessary averaged condition. Use the preceding \(W=(A/\Lambda)V\), and decompose \(V\) along \(\Omega=\operatorname{curl}V\). One obtains

\[
\tfrac{\lambda}{4}\overline{\|\Omega\|_2^2}
\le \overline{\int |\Omega|^2
\left(\tfrac{A^2}{8}(|V_\parallel|^2+6|V_\perp|^2)
-\tfrac{|A|}{\sqrt3}|\Omega|\right)dx}.
\]

In the physical self-similar variables the left side before rescaling is \(\tfrac12\partial_s\|\nabla W\|_2^2+\|\nabla W\|_2^2/4\), multiplied by the common time-scaling factor of the right side. The periodic derivative averages to zero. To recover the displayed condition, multiply the averaged inequality by \(\Lambda^3/A^2\). All pairings in the multiplier argument converge under the reciprocal-distance decay. In particular the bracket must be positive on a set of nonzero measure for any nonzero exact profile.

## The helicity balance for a reciprocal-distance tail

Let \(V(s,x)\) be smooth and periodic in similarity time. Write \(\Omega=\operatorname{curl}V\), \(D_sV=\partial_sV+(V+x\cdot\nabla V)/2\), and

\[
R_\lambda=\lambda D_sV-\Delta V+A\Omega\times V,
\qquad \nabla\cdot V=0.
\]

Assume the reciprocal-distance expansion and its differentiated bounds through three spatial derivatives, so \(V=\rho^{-1}H(s-2\log\rho,\theta)+O(\rho^{-3})\) and \(\Omega=\rho^{-2}\Xi(s-2\log\rho,\theta)+O(\rho^{-4})\). Here \(\rho=|x|\) and \(\theta=x/\rho\). The time phase makes \(D_sV=O(\rho^{-3})\). All estimates are uniform over the period. Let

\[
h=\overline{\int_{S^2}H\cdot\Xi\,d\theta},\qquad
k=\overline{\int_{\mathbb R^3}\Delta V\cdot\Omega\,dx}.
\]

The bulk helicity \(\int V\cdot\Omega\) can have a logarithmic divergence. Work on the ball \(B_R\) first. Write \(S V=(V+x\cdot\nabla V)/2\). The product rule gives \(\operatorname{curl}S V=\Omega+(x\cdot\nabla\Omega)/2\). Consequently

\[
(SV)\cdot\Omega+V\cdot\operatorname{curl}SV=\tfrac12\nabla\cdot(x(V\cdot\Omega)).
\]

Applying this identity to \(R_\lambda\cdot\Omega+V\cdot\operatorname{curl}R_\lambda\), the temporal contribution is the derivative of the truncated helicity. Its average is zero at each finite radius. The drift contributes \(\lambda R/2\) times the average integral of \(V\cdot\Omega\) over the sphere of radius \(R\), which tends to \(\lambda h/2\). The derivative identity \(\nabla\cdot(V\times X)=X\cdot\Omega-V\cdot\operatorname{curl}X\) lets the Laplacian contribute \(-2k\) in the limit. It also shows that the convection contributes only a boundary term, since \((\Omega\times V)\cdot\Omega=0\). The boundary terms for the Laplacian, convection and residual are \(O(R^{-2})\) because each corresponding vector field \(X\) is \(O(R^{-3})\). The bulk integral of \(R_\lambda\cdot\Omega\) is absolutely convergent. This proves

\[
\overline{\langle\Omega,R_\lambda\rangle}=\lambda h/4-k.
\]

The test field \(\Omega\) is solenoidal and in \(L^2\). Thus Leray projection preserves the pairing, and an exact unforced center must have \(\lambda h=4k\). In contrast with the enstrophy balance, the velocity amplitude cancels. When \(h\ne0\), helicity selects a second candidate squared length for a fixed shape. When \(h=0\), it requires \(k=0\). The physical residual of \(W(s,y)=(A/\Lambda)V(s,y/\Lambda)\) satisfies

\[
\|F\|_{L^2_{s,y}}\ge
\frac{|A|}{\lambda^{3/4}}\frac{|\lambda h/4-k|}{\sqrt{\overline{\|\Omega\|_2^2}}}.
\]

A distant tail or energy repair of the kind described here preserves \(h\) and changes \(k\) by an amount tending to zero. This follows from Cauchy–Schwarz, since those repairs tend to zero in the spatial gradient and Laplacian norms. The probe integrates \(h/(4\pi)\) exactly on the sphere and estimates \(k/\pi^2\) either by quadrature or by rational beta integration. [Helicity probe](helicity_profile_probe.py)

There is also a phase-resolved identity. Write \(c(\tau)=\int_{S^2}H(\tau,\theta)\cdot\Xi(\tau,\theta)\,d\theta\), and let \(C\) be a periodic primitive of \(c-h\). The leading radial integral from \(1\) to \(R\) is \(h\log R+[C(s)-C(s-2\log R)]/2\). Hence

\[
\mathcal H_*(s)=\lim_{R\to\infty}\left[\int_{B_R}V\cdot\Omega-h\log R+\tfrac12 C(s-2\log R)\right]
\]

exists and is periodic. If the far-field expansion has the same bounds after one phase derivative, the remainder converges in \(C^1\). In the truncated equation the derivative of the oscillatory subtraction cancels the oscillatory part of the drift boundary. With \(k(s)=\int\Delta V(s)\cdot\Omega(s)\), this gives

\[
2\langle\Omega,R_\lambda\rangle(s)=\lambda\mathcal H_*'(s)+\lambda h/2-2k(s).
\]

The nonzero time harmonics therefore supply further conditions even after the averaged helicity is matched.

If \(hk<0\), the lower bound is positive uniformly over all \(\lambda>0\) at a fixed nonzero amplitude. Set \(a=|h|/4\) and \(b=|k|\). The scalar function \((a\lambda+b)\lambda^{-3/4}\) has its minimum at \(\lambda=3b/a\), where it equals \(4a^{3/4}b^{1/4}/3^{3/4}\). In the normalized quantities \(h_0=h/(4\pi)\), \(k_0=k/\pi^2\) and \(Y_0^2=\overline{\|\Omega\|_2^2}/\pi^2\), the fourth power of the resulting physical lower bound is

\[
\frac{256|A|^4\pi |h_0|^3 |k_0|}{27(Y_0^2)^2}.
\]

Lower endpoints for \(\pi,|k_0|\) and an upper endpoint for \(Y_0^2\) suffice for a rational certificate. The opposite-sign condition alone excludes a nonzero rescaling of the fixed shape from being an exact unforced profile at every positive length and every nonzero amplitude.

A core deformation can change \(k\) at fixed \(h\). For a steady axisymmetric swirl \(G=g(r,z)e_\phi\) with fast decay, put \(C=\operatorname{curl}G\). The swirl and poloidal components are pointwise orthogonal, so both \(\langle\Delta G,\operatorname{curl}G\rangle\) and \(\langle\Delta C,\operatorname{curl}C\rangle\) vanish. For decaying solenoidal fields, \(K(U,W)=\langle\Delta U,\operatorname{curl}W\rangle\) is symmetric by integration by parts. In particular \(K(G,C)=-\|\Delta G\|_2^2\), using \(\operatorname{curl}C=-\Delta G\). For a periodic background use the phase-average pairing. The deformed field then has bulk helicity pairing

\[
k(V+aG+bC)=k(V)+2a\overline{K(V,G)}+2b\overline{K(V,C)}-2ab\|\Delta G\|_2^2.
\]

At any prescribed positive \(\lambda\), this equation has a unique \(b\) achieving \(k=\lambda h/4\) for every \(a\) except the single pole. The identity leaves enstrophy and the full momentum equation as separate constraints. Taking \(g=rz(1+|x|^2)^{-m}\) with integer \(m\ge3\) keeps the combined half-period and rotation symmetries and leaves the leading trace intact.

A second deformation takes \(G_p=\operatorname{curl}(\chi_p V)\), with \(t_0=(1+|x|^2)^{-1}\) and \(\chi_p=1-(1-t_0)^p\) for a positive integer \(p\). This preserves incompressibility and both far-field coefficients because \(G_p=O(\rho^{-4})\). The same construction can act on just the symmetry group of one Fourier pair. As \(p\to\infty\), \(G_p\to\Omega\) in \(H^2\) for the decaying smooth profiles considered here. For the derivative estimates use \(|\nabla^j t_0|\lesssim_j t_0(1+\rho)^{-j}\) and \(\binom{p}{\ell}t_0^\ell(1-t_0)^{p-\ell}\le1\). Derivatives of \((1-t_0)^p\) tend to zero pointwise and are bounded by \(O((1+\rho)^{-j})\) through order three. After taking a curl, dominated convergence applies through order two. Therefore

\[
\frac{d}{da}k(V+aG_p)\bigg|_{a=0}=2\overline{K(V,G_p)}
\longrightarrow 2\overline{\langle\Delta V,\operatorname{curl}\Omega\rangle}
=-2\overline{\|\Delta V\|_2^2}.
\]

The direction changes the signed bulk helicity of any nonzero profile while leaving its trace unchanged. If applied to the fundamental Fourier group only, the last limit contains only that group's Laplacian norm. The fit computes real balance factors of the sampled quadratic and compares their projected momentum costs. [Localized vorticity response](vorticity_response_probe.py)

The sign of the squared-step term depends on the Fourier polarization of the correction. With \(T=(-\Delta)^{1/2}\), write \(V=V_++V_-\) in the solenoidal Fourier eigenspaces of curl, whose eigenvalues are respectively \(+|\xi|\) and \(-|\xi|\) in the convention where the Laplacian is \(-|\xi|^2\). Plancherel gives

\[
k=\overline{\|T^{3/2}V_-\|_2^2}-\overline{\|T^{3/2}V_+\|_2^2}.
\]

The pairings are finite by interpolation between the gradient and Laplacian norms. A response that applies a scalar cutoff and then takes a curl can carry both polarizations. Its derivative can have the desired sign while its quadratic term limits the correction. This gives a reason to test the two curl polarizations independently in the velocity basis.

The same decomposition quantifies how far the core must move to change the helicity. In the \(L^2_s\dot H^{3/2}_x\) norm, the quadratic form \(k\) is represented by an operator with norm one. For a correction \(U\), write \(S=\|V\|_{L^2_s\dot H^{3/2}_x}^2\) and \(r=\|U\|_{L^2_s\dot H^{3/2}_x}\). Then \(|k(V+U)-k(V)|\le 2\sqrt S\,r+r^2\). A prescribed change of size \(d\) requires \(r\ge\sqrt{S+d}-\sqrt S\). An upper bound on \(S\) follows by interpolating the gradient and Laplacian norms. Thus a small correction in the critical velocity norm alone can miss a substantial required change in this higher derivative norm.

The separation can be implemented without a fractional multiplier. Let \(J(x_1,x_2,x_3)=(x_1,x_2,-x_3)\) and let \(J_*U(x)=J U(J^{-1}x)\). The two projections \((U\pm J_*U)/2\) preserve solenoidality and commute with the prescribed proper rotations. Curl reverses the parity under \(J_*\), while the Laplacian preserves it. A parity eigenfield \(G\) and its curl \(C\) therefore have zero self-pairings \(K(G,G)\) and \(K(C,C)\), with the strictly negative mixed pairing \(K(G,C)=-\|\Delta G\|_2^2\) for nonzero \(G\). Applying this to either parity of the fundamental localized vorticity gives a two-direction basis with both helicity signs in the same Fourier group. [Parity-separated fit](helicity_core_fit.py)

For a shape with \(h\ne0\) and nonzero enstrophy production \(T_0=\overline{\langle\Delta V,\Omega\times V\rangle}\), the two averaged identities fix both scalars. If \(Y_0^2=\overline{\|\nabla V\|^2}\) and \(Z_0^2=\overline{\|\Delta V\|^2}\) here denote the unnormalized integrals, the only possible choices are

\[
\lambda=4k/h,\qquad A=(\lambda Y_0^2/4+Z_0^2)/T_0.
\]

A positive length requires \(hk>0\). In a shape direction \(U\) preserving the leading trace, \(D\lambda[U]=4Dk[U]/h\). Differentiating the second identity then gives

\[
D A[U]=\bigl(Y_0^2 D\lambda[U]/4+\lambda D Y_0^2[U]/4+D Z_0^2[U]-A D T_0[U]\bigr)/T_0.
\]

This eliminates the two adjustable scalars on any branch where their denominators stay nonzero. The rest of the projected momentum equation still has to hold. [Joint parameter probe](balance_profile_parameters.py)

There is also a finite balance equation at fixed \(A,\lambda\). Let \(G,C\) be the parity pair restricted to the fundamental temporal frequencies \(n=\pm1\). The averaged enstrophy defect for \(V+aG+bC\) is quadratic in \(a,b\). Its possible cubic term is the average of a product of three corrections, whose total temporal frequency is always odd. Helicity already gives \(b=(k_*-k-2a K(V,G))/(2K(V,C)-2a\|\Delta G\|_2^2)\). Multiplying the enstrophy equation by the squared denominator therefore gives a quartic in \(a\). Roots at the pole require a separate check. The current sampled search skips the pole and tests the other isolated roots in a bounded interval against the full momentum residual.

For a candidate root, rational interval coefficients for the two moment identities would give a proof of exact simultaneous balance if the quartic has opposite signs at two rational endpoints and the helicity denominator stays nonzero in between. The full residual has six coefficients \(R_{00},R_{10},R_{01},R_{20},R_{11},R_{02}\) in the same two parameters. An exact norm bound at rational parameters \((a_0,b_0)\) extends to the interval root by the triangle inequality using \(|a-a_0|\), \(|b-b_0|\), \(|a^2-a_0^2|\), \(|ab-a_0b_0|\) and \(|b^2-b_0^2|\) times the corresponding five coefficient norms. Leray projection has norm one, so the coefficient bounds may use the unprojected fields. This avoids treating floating-point balance factors as exact inputs.

Holding \(A\) fixed and letting the length be determined by helicity gives another small system. For each fixed \(a\), the function \(k(V+aG+bC)\) is affine in \(b\) because \(K(C,C)=0\). Substitution of \(\lambda=4k/h\) into the averaged enstrophy equation gives a cubic in \(b\), since \(Y_0^2,Z_0^2,T_0\) are quadratic in this fundamental pair. A candidate root is admissible only when \(k/h>0\). Momentum evaluation on that branch uses the length determined by the root.

The same cutoff gives a lower bound in the norm used by a free inverse. Let \(F=\mathbb P R_\lambda\) be the dimensionless projected residual, let \(z\in L^2_s\dot H^1_x\) be periodic with \((\lambda D_s-\Delta)z=F\), and let \(B\ge\|F\|_{L^2_{s,x}}\). Take \(G_p=\operatorname{curl}(\chi_p V)\) on the entire velocity. Pairing the free equation with \(G_p\) and integrating by parts gives

\[
\overline{\langle G_p,F\rangle}
=\overline{\langle \lambda D_s^*G_p-\Delta G_p,z\rangle},
\qquad D_s^*=-\partial_s-1-\tfrac12 x\cdot\nabla.
\]

The integration is justified by first cutting off the test at large radius. Here \(G_p=O(\rho^{-4})\), so the extra terms, weighted by \(\rho\), tend to zero in \(L^2_{s,x}\). Hardy's inequality \(\|z/\rho\|_2\le 2\|\nabla z\|_2\) controls the pairing with those terms and with the limit. Applying the same inequality to the displayed identity and using the helicity defect for the uncut vorticity yields

\[
\|z\|_{L^2_s\dot H^1_x}\ge
\frac{\bigl(|\lambda h/4-k|-B\|\Omega-G_p\|_{L^2_{s,x}}\bigr)_+}
 {2\|\rho(\lambda D_s^*G_p-\Delta G_p)\|_{L^2_{s,x}}}.
\]

When the helicity defect is nonzero, some finite cutoff produces a positive numerator. The cutoff is important here because the free inverse can carry its own reciprocal-distance trace. Direct integration by parts with \(\Omega\) can leave a drift boundary pairing with that trace.

## Changing the tail at small gradient cost

The helicity exclusion for a fixed leading trace is sensitive to the choice of norm. Let \(V\) have the phase-matched reciprocal-distance expansion above and \(h(V)\ne0\). Let \(W_-\) be the odd part of its leading tail under the vertical reflection \(J_*\). For temporal harmonic \(n\), \(W_{-,n}\) is solenoidal and homogeneous of complex degree \(-1-2in\omega\). The identity

\[
\operatorname{curl}(x\times W_{-,n})=-(1-2in\omega)W_{-,n}
\]

gives a degree-zero vector potential \(A_n=-(x\times W_{-,n})/(1-2in\omega)\). Take a smooth radial cutoff \(\chi(\rho/R)\) that is zero below one and one above two, and put \(U_R=\operatorname{curl}(\chi A)\). This is solenoidal and agrees with \(W_-\) outside radius \(2R\). It is odd under \(J_*\). The original proper rotations and phase symmetries are preserved. The bounds \(|\nabla^j U_R|\lesssim \rho^{-1-j}\) outside \(R\) give uniform-in-phase gradient and Laplacian bounds \(O(R^{-1/2})\) and \(O(R^{-3/2})\), respectively.

The self-helicity of either reflection parity vanishes, both in the spherical pairing and in the bulk pairing. Hence the trial \(V+cU_R\) satisfies

\[
h(V+cU_R)=(1+c)h(V),\qquad k(V+cU_R)=k(V)+2c\,\overline{K(V,U_R)}.
\]

The bulk cross term tends to zero by the derivative bounds. For all large \(R\), the real choice

\[
c_R=\frac{k(V)-\lambda h(V)/4}{\lambda h(V)/4-2\overline{K(V,U_R)}}
\]

enforces the averaged helicity identity exactly. It stays bounded as \(R\to\infty\). The even leading component stays fixed and is nonzero because the original helicity was nonzero. Thus tail helicity can be corrected while the velocity perturbation tends to zero in the gradient and Laplacian norms.

The free periodic inverse exhibits the same small change. Write \(F(V)=\mathbb P R_\lambda(V)\) and \(\mathcal R_\lambda=(\lambda D_s-\Delta)^{-1}\) on periodic solenoidal sources in \(L^2_{s,x}\). At fixed positive \(\lambda\), this inverse is bounded into \(L^2_s\dot H^1_x\), by scaling the free estimate at viscosity one. Its application to the linear residual change is exactly \(c_R U_R\). The mixed and quadratic convection changes vanish inside \(R\), decay as \(O(\rho^{-3})\) outside \(R\), and therefore have \(L^2\) norm \(O(R^{-3/2})\). It follows that

\[
\|\mathcal R_\lambda(F(V+c_R U_R)-F(V))\|_{L^2_s\dot H^1_x}=O(R^{-1/2}).
\]

The same estimate holds in \(C_s\dot H^1_x\cap L^2_s\dot H^2_x\) for periods below two. The cutoff bounds are uniform in phase, and the free inverse is bounded from \(L^2_{s,x}\) into this space at fixed \(\lambda>0\).

The raw \(L^2\) cost behaves differently. The linear drift action is supported on the cutoff annulus, and \(U_R(s,x)=R^{-1}U_1(s-2\log R,x/R)\) gives \(\|D_sU_R\|_2=R^{1/2}\|D_sU_1\|_2\). The last norm is positive. A drift solution vanishing in a ball would vanish everywhere by its radial characteristics, in conflict with this nonzero tail. If the input helicity defect is nonzero, \(c_R\) tends to a nonzero number, so the raw projected residual difference grows at order \(R^{1/2}\). The other terms are \(O(R^{-3/2})\) for the annular cutoff. [Free estimate](RadialProfileCertificate.md#a-nonlinear-residual-and-a-period-test) · [Trace compactness](ProfileFourier.md)

One can also dilate a rationally smoothed odd tail \(U_1\) by the same formula. Its leading trace is still \(W_-\), and its mixed convection is \(O(R^{-1})\) in \(L^2\). In rotational form the estimate uses \(\|U_R\|_\infty=O(R^{-1})\), \(\|\operatorname{curl}U_R\|_3=O(R^{-1})\), \(V\in L^6\) and \(\operatorname{curl}V\in L^2\), uniformly in phase. Its self convection is \(O(R^{-3/2})\). The free-inverse estimate and the growing raw residual therefore persist. The identity

\[
\|(\lambda D_s-\Delta)U_R\|_{L^2_{s,x}}^2
=\lambda^2 R\|D_sU_1\|_2^2
 +R^{-3}\|\Delta U_1\|_2^2
 +\frac{\lambda}{2R}\|\nabla U_1\|_2^2
\]

uses \(\overline{\langle -\Delta U,D_sU\rangle}=\|\nabla U\|_2^2/4\). The phase translation in \(U_R\) preserves averaging and is needed to preserve the leading trace. Cauchy–Schwarz bounds the cross term in the exact balance factor by \(|2\overline{K(V,U_R)}|\le 2R^{-3/2}\|\nabla V\|_2\|\Delta U_1\|_2\). Thus rational bounds on the four undilated moments suffice to enclose the exact correction's gradient and linear residual costs simultaneously. [Rational cutoff probe](tail_helicity_swap.py) · [Dilation enclosures](certify_dilated_tail.py)

For the two-step modal checkpoint at frequency \(16\) and \(\lambda=53\), these calculations give the following enclosures for the unique exact helicity correction along each dilated tail. The residual column measures only the linear change \(c_R(\lambda D_s-\Delta)U_R\).

| Dilation \(R\) | Coefficient \(c_R\) | Gradient norm divided by \(\pi\) | Linear residual norm divided by \(\pi\) |
| ---: | ---: | ---: | ---: |
| 4 | \([-2.44383,-1.17628]\) | \([5.41888,11.25820]\) | \([89.18058,185.28005]\) |
| 16 | \([-1.66084,-1.52155]\) | \([3.50473,3.82557]\) | \([219.23615,239.30558]\) |
| 64 | \([-1.59689,-1.57950]\) | \([1.81911,1.83913]\) | \([453.72058,458.71257]\) |

### Imposing helicity, both tail equations, and phase energy together

Under the trial's proper rotational symmetries, the small-gradient helicity construction can impose all these identities at once. Fix a large dilation \(R\). For a real parameter \(c\) in a small interval about the exact helicity balance \(c_R\), the profile \(V+cU_R\) already has phase-matched leading trace \(W_++(1+c)W_-\), where \(W_+\) is the vertically even part. The leading vorticity has a positive squared norm integrated over the sphere and phase circle, bounded below uniformly in \(c\). Indeed \(W_+\ne0\) since \(h(V)\ne0\). A curl-free and solenoidal harmonic component of degree \(-1-2in\omega\) must vanish. For \(n\ne0\), its Cartesian components would have a nonreal spherical Laplacian eigenvalue. For \(n=0\), each component would be constant on the sphere times \(\rho^{-1}\), and the divergence equation again forces zero. The curls of the two reflection parities are orthogonal after spherical integration. The phase-energy annulus uses a logarithmic interval spanning one full phase period, so the even velocity part supplies its uniform lower bound.

First enforce the degree-\(-3\) equation with a more distant cutoff. Its required coefficient depends polynomially on \(c\) because the spherical pressure solve is linear and its source is quadratic in the leading coefficient. Then impose the phase energy identity by the overlapping annulus farther out. For fixed \(R\), the decay estimates for both repairs hold uniformly on the compact interval of \(c\). The energy contraction has a common factor below one, so its fixed point and resulting velocity are continuous in \(c\) in the gradient and Laplacian norms. The annular repair leaves the two tail coefficients unchanged. [Second tail equation](CounterrotatingProfile.md#the-equation-for-the-degree--3-tail) · [Overlapping annulus](CounterrotatingProfile.md#matching-energy-through-the-leading-tail)

The helicity defect of \(V+cU_R\) is affine in \(c\) with nonzero slope. Its two endpoint values have opposite signs. The more distant repairs leave the leading coefficient fixed and change the bulk pairing by arbitrarily small uniformly bounded amounts, since the bulk pairing is continuous in the gradient and Laplacian norms. Choose the two repair radii so the endpoint signs persist. The intermediate value theorem then gives one profile satisfying helicity, both far-field equations, and the energy identity at every phase. The more distant repairs have arbitrarily small differential residual and hence arbitrarily small free-inverse residual. As \(R\to\infty\), the total change can tend to zero in both the gradient and Laplacian norms and in the free-inverse residual norm. This argument applies to the averaged helicity pairing and leaves the full momentum equation as the remaining requirement.

A simple enstrophy zero along a core direction can be retained during all these repairs. Let \(V_a=V+aU\), where \(U\) preserves the leading tail, and suppose the enstrophy defect of \(V_a\) has opposite signs at two finite parameters \(a_-,a_+\). Use the odd tail correction with coefficient \(c_R(a)+b\), where \(c_R(a)\) is the exact helicity balance for \(V_a\) and \(b\in[-\varepsilon,\varepsilon]\). The coefficient is continuous and uniformly bounded for large \(R\). The enstrophy sign on the two \(a\) edges persists uniformly in \(b\), because the tail increment tends to zero in the phasewise gradient and period-averaged Laplacian norms and the enstrophy functional is continuous there. The helicity signs on the two \(b\) edges are opposite with magnitude bounded below uniformly in \(a\), since the affine slope converges uniformly to a nonzero multiple of the fixed leading helicity.

Make the second-tail and phase-energy repairs uniformly small over this parameter rectangle. The corrected defects are continuous and retain the strict edge signs. After choosing their signs to point outward on the corresponding edges, subtract the pair of defects from the two parameters and project back to the rectangle. Brouwer's fixed-point theorem gives a fixed point. The strict signs exclude boundary fixed points, and at an interior fixed point both defects vanish. The resulting profile satisfies the two averaged balances, both tail equations, and phase energy. A steady swirl with strictly negative enstrophy quadratic coefficient and positive starting defect supplies two possible enstrophy brackets. [Quadratic swirl direction](CounterrotatingProfile.md#a-steady-swirl-that-lowers-the-enstrophy-defect)

## Stability of a positive enstrophy defect

At fixed \(\lambda>0\) and amplitude \(A\), let \(Q=-\Delta\), \(B(U,W)=(U\cdot\nabla)W\), and define

\[
E(V)=\tfrac{\lambda}{4}\|\nabla V\|_2^2+\|QV\|_2^2
       +A\langle QV,B(V,V)\rangle.
\]

Inner products and norms here average over the phase unless a spatial norm is marked. An exact solution has \(E(V)=0\). Fix a smooth phase-periodic center with the stated spatial decay. Let \(C_V W=B(V,W)+B(W,V)\) and take an upper bound \(M\) for \(\|C_V\|_{L^2_s\dot H^1_x\to L^2_{s,x}}\) from the uniform sup and weighted derivative bounds. For a solenoidal perturbation \(W\), write \(r=\|\nabla W\|_2\), \(d=\|QW\|_2\), and \(g(s)=\|\nabla W(s)\|_{L^2_x}\). There is a one-sided bound

\[
E(V+W)\ge E(V)-Lr-Nr^2
-\tfrac{27}{4}(|A|K)^4\overline{g^6}+\tfrac12d^2,
\]

where \(C\) is the whole-space Sobolev constant for \(\dot H^1\to L^6\), \(K=C^{3/2}\), and one may take

\[
\begin{aligned}
L&=\tfrac{\lambda}{2}\|\nabla V\|_2+
   \|\nabla(2QV+A B(V,V))\|_2+|A|M\|QV\|_2,\\
N&=A^2 M^2+|A|C^2 \sup_s\|\nabla QV(s)\|_{L^{3/2}_x}.
\end{aligned}
\]

For the linear terms, integrate \(\langle QW,2QV+A B(V,V)\rangle\) once by parts and apply the bound on \(C_V\) to the remaining linear convection. For the quadratic terms, the pairing of \(QV\) with \(B(W,W)\) moves its derivative onto \(QV\) by incompressibility and is bounded by spatial Hölder and Sobolev. The other quadratic pairing is bounded by \(|A|Mrd\le d^2/4+A^2M^2r^2\). At each phase, interpolation between \(L^2_x\) and \(L^6_x\) for \(\nabla W\) bounds the cubic pairing by \(|A|K g(s)^{3/2}\|QW(s)\|_{L^2_x}^{3/2}\). Maximizing \(b z^{3/2}-z^2/4\) for \(z\ge0\) gives \(27b^4/4\), which absorbs the remaining term into the Laplacian dissipation. The positive drift square \(\lambda r^2/4\) can be dropped. These estimates first apply to smooth fields and extend by density for perturbations with finite displayed norms.

In particular, if \(E(V)>0\), the enstrophy defect stays positive for sufficiently small \(r\) among perturbations with a fixed bound \(\sup_s g(s)\le R_*\), even with arbitrarily large Laplacian norm. Indeed \(\overline{g^6}\le R_*^4 r^2\). This applies to the dilated tail correction and bounds how much a phase-periodic validation step must alter the core in the averaged gradient norm. [Linear convection bound](RadialProfileCertificate.md#verifying-a-finite-matrix-with-the-phase-condition)

The same inequality applies at the formal value \(\lambda=0\) used to define the length-independent enstrophy coefficient. Its constant term is positive for the expanded checkpoint at amplitude \(459\), by exact integration. Consequently a whole neighborhood in the averaged gradient norm, restricted by any fixed upper bound on the phasewise gradient, has positive length-independent defect. Adding the nonnegative term \(\lambda\|\nabla(V+W)\|_2^2/4\) rules out every positive length in that neighborhood, with the amplitude and frequency held fixed. [Exact coefficient for the expanded checkpoint](CounterrotatingProfile.md#varying-the-physical-length-scale)

The one-sided direction is essential. For a finite-temporal-mode trial with \(E(V)<0\), choose an even frequency index \(n\) above twice its largest temporal index. Let \(W_j\) be the product of \(\cos(n\omega s)\) and a spatial field proportional to \(\operatorname{curl}(\psi(x)\sin(jx_3)e_3)\), with a smooth radial compactly supported cutoff \(\psi\) for which the curl is nonzero. Normalize so that \(\|QW_j\|_2=1\). Differentiating the oscillation gives \(\sup_s\|\nabla W_j(s)\|_{L^2_x}=O(j^{-1})\). The azimuthally invariant field satisfies the proper rotational symmetries, and the even temporal index retains the half-period symmetry. Its compact support preserves the leading helicity. Its bulk self-helicity vanishes because the field is purely azimuthal and its curl is meridional. The mixed helicity vanishes by temporal orthogonality.

In \(E(V+cW_j)\) the linear term vanishes since the frequency of \(W_j\) exceeds every frequency in the first variation at \(V\). The cubic term vanishes because the average of the cubed time factor is zero. The quadratic coefficient is \(1+O(j^{-1})\), by the same bounds for the mixed convection and the positive drift square. Choosing a real \(c_j\) with \(c_j^2=-E(V)/(1+O(j^{-1}))\), using the actual quadratic coefficient, then restores enstrophy exactly with the helicity unchanged. Although the perturbations tend to zero in the phasewise gradient norm, their Laplacian norm tends to \(\sqrt{-E(V)}\). This gives a reason to retain quantitative control of second derivatives when using both averaged balances in a validation argument.
