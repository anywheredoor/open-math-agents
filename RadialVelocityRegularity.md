# A local radial velocity criterion at a first singularity

Let \(u\) be the whole-space, unforced unit-viscosity classical evolution from smooth finite-energy data, with its canonical pressure. Suppose it exists on \([0,T)\), where \(0<T<\infty\), with uniformly bounded kinetic energy. There is an absolute \(\varepsilon_*>0\) such that \((x_0,T)\) is regular whenever, for some \(r_0>0\) and \(t_0<T\),

\[
\sup_{t_0<t<T}\ \sup_{\sqrt{T-t}\le r\le r_0}
\left(\frac1{r^3}\int_{B_r(x_0)}| (x-x_0)\cdot u(t,x)|^2\,dx\right)^{1/2}
\le \varepsilon_* .
\tag{1}
\]

This is scale invariant and uses only radii at least \(\sqrt{T-t}\). A sufficient bound in (1) is smallness of the centered Morrey norm \(\sup_{r\in[\sqrt{T-t},r_0]}(r^{-1}\int_{B_r}|u_r|^2)^{1/2}\), where \(u_r=(x-x_0)\cdot u/|x-x_0|\). In particular, by the weak \(L^3\) estimate on finite-measure sets, a sufficiently small \(L^{3,\infty}(B_{r_0}(x_0))\) norm of this radial component uniformly near \(T\) suffices. There is no bound on the full velocity in a Type I norm in this argument.

## Weighted pressure work

Translate \(x_0\) to zero. For a solenoidal velocity \(v\) in normalized coordinates, write \(R=y\cdot v\) and use the weight and energies

\[
w(y)=(2+|y|^2)^{-2/3},\qquad
E=\int w|v|^2,\qquad D=\int w|\nabla v|^2,\qquad
Q=\left\|\frac{R}{2+|y|^2}\right\|_2 .
\]

The pressure is \(P=\sum_{i,j}\mathcal R_i\mathcal R_j(v_iv_j)\). The weight \(w^2\) belongs to \(A_2\). It is comparable to \((1+|y|)^{-8/3}\). On balls separated from zero by at least twice their radii, it is comparable to a constant. For the remaining large balls, the averages of the weight and its reciprocal are bounded by multiples of the radius to powers \(-8/3\) and \(8/3\), respectively. The small balls near zero have uniform bounds. Weighted singular integral boundedness and the Gagliardo–Nirenberg inequality give

\[
\|wP\|_2+\|w|v|^2\|_2
\le C\|\sqrt w\,v\|_4^2
\le C E^{1/4}(D+E)^{3/4}.
\tag{2}
\]

For the last inequality, use \(|\nabla\sqrt w|\le C\sqrt w\) and apply the ordinary \(L^2\)-to-\(L^6\) Sobolev interpolation to \(\sqrt w\,v\). [Coifman and Fefferman's weighted singular integral theorem](https://doi.org/10.4064/sm-51-3-241-250)

The two nonlinear fluxes in the weighted energy identity have the common factor \(v\cdot\nabla w=-(4/3)w R/(2+|y|^2)\). Thus their absolute sum after combining the pressure and kinetic head is bounded by \(C Q E^{1/4}(D+E)^{3/4}\). The same estimate holds with either part of \(R\) cut off on an arbitrary measurable set, using the corresponding restricted \(Q\). This uses the actual canonical pressure for purposes of (2), although adding any spatial constant to it makes no change in the full weighted flux.

To estimate \(Q\) on a slice scaled by a length \(\sqrt{T-t}\le\ell\le r_0\), use \(v(y)=\ell u(t,\ell y)\) and split into \(|\ell y|\le r_0\) and its exterior. Condition (1) bounds the inner contribution \(Q_{\rm in}\le C\varepsilon_*\). On \(|x|\le\ell\) use the radius-\(\ell\) bound. On the shell \(2^j\ell<|x|\le2^{j+1}\ell\), intersected with \(B_{r_0}\), the contribution to \(Q_{\rm in}^2\) is at most \(C\varepsilon_*^2 2^{-j}\), by the fourth power of radial decay in the squared denominator. The exterior contribution follows from the whole-space energy \(E_0=\sup_{t<T}\|u(t)\|_2^2\):

\[
Q_{\rm out}^2
\le \ell\int_{|x|>r_0}\frac{|u(t,x)|^2}{|x|^2}\,dx
\le \ell E_0/r_0^2 .
\tag{3}
\]

## Decay in similarity variables

Use \(\tau=T-t\), \(s=-\log\tau\) and \(U(s,y)=\sqrt\tau\,u(t,\sqrt\tau y)\). In this frame the unforced equation contains the free drift \((y/2)\cdot\nabla U+U/2\). Pairing the equation with \(wU\) gives

\[
\frac12 E'(s)+D(s)+\int c_w(y)|U|^2
=\int (P+|U|^2/2)U\cdot\nabla w,
\qquad
c_w=-\tfrac12\Delta w-\tfrac14(w+y\cdot\nabla w).
\tag{4}
\]

The identity can first be tested with a radial large-ball cutoff. On compact time intervals before \(T\), the velocity is bounded and has finite energy and the canonical pressure is in \(L^2\). These bounds and the fixed cutoff derivative bounds justify removing that cutoff, including in the linear drift term. Direct differentiation with \(z=|y|^2\) gives

\[
\frac{c_w}{w}=\frac{12-(20/9)z+z^2/3}{4(2+z)^2}\ge\frac1{32}.
\tag{5}
\]

After subtracting \((2+z)^2/8\) in the numerator, the resulting quadratic has positive leading coefficient and discriminant \(-704/324\).

Use (2) and the split yielding (3). The inner contribution is at most \(C\varepsilon_*(D+E)\). For the exterior use Young's inequality,

\[
C Q_{\rm out} E^{1/4}(D+E)^{3/4}
\le \eta (D+E)+C_\eta Q_{\rm out}^4 E .
\]

First fix a sufficiently small absolute \(\eta\), then a sufficiently small \(\varepsilon_*\). From (4)–(5) one obtains absolute \(c,C>0\) such that

\[
E'(s)+D(s)+cE(s)\le C Q_{\rm out}(s)^4 E(s).
\tag{6}
\]

Here \(Q_{\rm out}(s)^4\le e^{-s} E_0^2/r_0^4\) by (3) with \(\ell=\sqrt\tau\). It is integrable in similarity time near \(T\). Starting at any sufficiently late smooth slice with finite \(E\), Grönwall gives \(E(s)\to0\) exponentially.

## The entire terminal cylinder

Once a single parabolically scaled slice has small weighted energy, the ordinary Navier–Stokes energy identity propagates smallness across a full terminal cylinder. In fact a sufficient one-slice condition is

\[
\ell\int_{\mathbb R^3}\frac{|u(t,x)|^2}{\ell^2+|x-x_0|^2}\,dx<\varepsilon_{\mathrm{kin}},
\qquad \ell=\sqrt{T-t}.
\]

For the proof shift and scale this slice to initial time zero and unit length, and keep the scale fixed. Use \(\widetilde w=(1+|y|^2)^{-1}\), and denote the corresponding energy and dissipation by \(\widetilde E,\widetilde D\). This weight satisfies \(|\Delta\widetilde w|\le C\widetilde w\), \(|\nabla\log\widetilde w|\le C\sqrt{\widetilde w}\), and \(\widetilde w^{4/3}\in A_{4/3}\). Put \(f=\sqrt{\widetilde w}\,v\). The pressure bound in \(L^{4/3}(\widetilde w^{4/3})\), followed by Hölder and Sobolev interpolation, gives

\[
\left|\int(P+|v|^2/2)v\cdot\nabla\widetilde w\right|
\le C\|f\|_{8/3}^2\|f\|_4
\le C\widetilde E^{3/4}(\widetilde D+\widetilde E)^{3/4}.
\]

Thus \(\widetilde E'+\widetilde D\le C(\widetilde E+\widetilde E^3)\). For every sufficiently small initial \(\widetilde E(0)\), Grönwall applied until the first crossing of \(\widetilde E=1\) gives

\[
\sup_{0\le\theta<1}\widetilde E(\theta)+\int_0^1\widetilde D(\theta)\,d\theta
\le C\widetilde E(0). \tag{7}
\]

The drift estimates above imply the one-slice condition for all sufficiently late \(t\), because \(\widetilde w\le C w\) when both are evaluated in the same coordinates. More generally, weighted energy tending to zero along a sequence of similarity slices suffices. The proof of (7) uses only the initial slice of each frozen cylinder and the evolution's energy identity there.

On any fixed ball, the weight is bounded below. Interpolating the local \(L^\infty_\theta L^2_y\) norm and \(L^2_\theta H^1_y\) norm in (7) gives \(\int_0^1\int_{B_3}|v|^3\le C\widetilde E(0)^{3/2}\). For pressure on \(B_1\), apply the double Riesz transform separately to the stress cut off in \(B_3\) and its exterior, using a cutoff equal to one on \(B_2\). The near term has small \(L^{3/2}\) spacetime norm by the unweighted singular integral estimate for the local stress. The far kernel at \(y\in B_1\) is bounded by \(C(1+|z|)^{-3}\le C\widetilde w(z)\) on the support of the far stress. Thus the far pressure is uniformly bounded on \(B_1\) by \(C\widetilde E(\theta)\).

The \(L^3\) velocity and \(L^{3/2}\) pressure integrals are small on the unit backward cylinder terminating at \((0,1)\). The classical \(\varepsilon\)-regularity criterion gives bounded velocity on a smaller terminal cylinder. Rescaling back proves regularity at \((x_0,T)\). [Caffarelli, Kohn and Nirenberg](https://doi.org/10.1002/cpa.3160350604) · [Related initial-slice concentration criteria of Kang, Miura and Tsai](https://arxiv.org/abs/2006.13145)

For example, assume along some sequence \(t_j\uparrow T\) that a core at scale \(a_j=o(\ell_j)\), \(\ell_j=\sqrt{T-t_j}\), obeys \(|u(t_j,x)|\le C a_j^{-1}(1+|x-x_0|/a_j)^{-1-\delta}\) on a fixed ball, with \(\delta>0\). Its weighted energy on radii below \(\ell_j\) is bounded by \(C(a_j/\ell_j)^{\min(2\delta,1)}\), with an additional logarithm at \(2\delta=1\). The portion on radii between \(\ell_j\) and the edge of the ball is \(O((a_j/\ell_j)^{2\delta})\), and the exterior is bounded by \(C\ell_j E_0\) for the fixed ball. Thus this isolated fast-concentrating geometry gives regularity. At a singular point the threshold \(\varepsilon_{\rm kin}\) is instead a lower bound on the weighted energy at every sufficiently late parabolic slice.

For example, suppose a proposed faster concentration has scale \(a(t)=o(\sqrt{T-t})\) and its radial product obeys \(|(x-x_0)\cdot u(t,x)|\le C(1+|x-x_0|/a(t))^{-\delta}\) on a fixed ball, with \(\delta>0\). On a ball of radius \(r\) the radial mean square in (1) is bounded by a constant times \((a(t)/r)^{\min(2\delta,3)}\) for \(r\ge a(t)\), with an additional logarithm only at \(2\delta=3\). This converges uniformly to zero for \(r\ge\sqrt{T-t}\). Such a faster radial concentration cannot accompany a singularity, even if the tangential velocity has a slower-decaying tail.

### A quantitative vorticity lower bound from the frozen slice

Under the pointwise similarity envelope \(|U(y)|\le M/(1+|y|)\), the frozen kinetic criterion implies a universal local enstrophy threshold at any proposed singular slice. The required radius is \(O(1+M^2/\varepsilon_{\rm kin})\). This step only needs the velocity envelope, rather than a differentiated far-field bound. Write \(w_1=(1+|y|^2)^{-1}\) and choose \(H\ge1\) of order \(1+M^2/\varepsilon_{\rm kin}\) so the exterior \(w_1\)-weighted kinetic energy beyond \(H\) is at most \(\varepsilon_{\rm kin}/4\). The estimate follows by integrating \(w_1M^2/(1+r)^2\) on the exterior.

Split the Biot–Savart expression into the vorticity multiplied by a cutoff \(\chi_R\), equal to one on \(B_R\) and supported in \(B_{2R}\), and its exterior complement. The inner velocity satisfies \(\|\nabla U_{\mathrm{in}}\|_2\le\|\chi_R\Omega\|_2\) by the Fourier multiplier bound. Hardy's inequality gives \(\|\sqrt{w_1}U_{\mathrm{in}}\|_2\le2\|\chi_R\Omega\|_2\). For \(R\ge2H\), move the exterior curl derivative from \(U\) onto the Biot–Savart kernel and cutoff. The kernel derivative away from the ball is \(O(|z|^{-3})\), and \(|U(z)|\le M/|z|\). The integral over \(|z|>R\) and the cutoff term on \(R<|z|<2R\) are both \(O(M/R)\), uniformly on \(B_H\). This representation can be justified by first applying the whole-space Helmholtz formula to \(\chi_L U\). Its additional curl and divergence terms involving \(\nabla\chi_L\) have size \(O(M/L)\) on each fixed ball and vanish in the limit.

Since \(\int_{B_H}w_1\le4\pi H\), choose \(R\) a sufficiently large absolute multiple of \(H\) to bound \(\|\sqrt{w_1}(U-U_{\mathrm{in}})\|_{L^2(B_H)}\) by \(\sqrt{\varepsilon_{\rm kin}}/4\). If the frozen slice has kinetic energy at least \(\varepsilon_{\rm kin}\), the triangle inequality now gives \(\|\Omega\|_{L^2(B_{2R})}\ge\sqrt{\varepsilon_{\rm kin}}/4\). Thus at a Type I singular center a fixed ball in similarity coordinates contains a definite vorticity mass at every late slice. This verifies the local lower input for the weighted pressure tests with an explicit radius dependence.

The same estimates hold with \(M\) replaced by a spatial weak \(L^3\) cap \(M_3\). On a ball of radius \(R\), the distribution-function bound gives \(\int |U|^q\le C_q M_3^q R^{3-q}\) for \(q=1,2\), uniformly in its center. Summing over exterior dyadic shells gives a weighted kinetic tail \(O(M_3^2/H)\) and the exterior Biot–Savart estimate \(O(M_3/R)\), using the integrated velocity in place of pointwise decay. This change preserves the universal vorticity threshold on a ball of radius \(O(1+M_3^2/\varepsilon_{\rm kin})\).

An explicit weighted lower bound can be obtained without a pointwise lower bound for the invariant density. Over one unit of diffusion time compare the drift \(-U-y/2+\alpha Jy\) to the corresponding Ornstein–Uhlenbeck drift with \(U=0\). Write \(\mathbb E_0\) for the free expectation and \(Z\) for the Girsanov density of the perturbed process. A bound \(\|U\|_\infty\le M\) gives \(\mathbb E_0 Z^{-1}\le e^{M^2/2}\) by the exponential martingale, since the diffusion coefficient is \(\sqrt2\). For a bounded nonnegative endpoint function \(f\), Cauchy–Schwarz then yields

\[
 \mathbb E_U f\ \ge\ e^{-M^2/2}\,
   \frac{(\mathbb E_0 f)^2}{\|f\|_\infty}
\]

when \(f\) is nonzero. If the starting point is in \(B_{R_0}\), the free endpoint has covariance \(2(1-e^{-1})I\) and mean in \(B_{e^{-1/2}R_0}\), uniformly in the rotating rate. Its expectation of \(f\) is at least \(c_{R,R_0}\int_{B_R}f\), with \(c_{R,R_0}\) the explicit minimum of these Gaussian densities on the two balls. For invariant densities or the backward densities used on long intervals, at least half the preceding mass lies in a fixed \(B_{R_0}\) by the second-moment bound. With \(f=|\Omega|^2\), the local lower enstrophy threshold and the bounded mild derivative estimate then give a strictly positive weighted lower bound uniformly after the first unit of backward time.

## Allowing angular oscillation in radial velocity

Fix \(0<\sigma<1/2\). On each sphere centered at \(x_0\), let
\(\Lambda_S=(1-\Delta_{S^2})^{1/2}\), where \(\Delta_{S^2}\) acts on the unit sphere. The same regularity conclusion holds if (1) is replaced by

\[
\sup_{t_0<t<T}\ \sup_{\sqrt{T-t}\le r\le r_0}
\left(\frac1{r^3}\int_{B_r(x_0)}
 \left|\Lambda_S^{-\sigma}\big((x-x_0)\cdot u(t,x)\big)\right|^2\,dx\right)^{1/2}
\le\varepsilon_\sigma . \tag{8}
\]

The smoothing on a sphere changes neither its radius nor the normalization under space-time scaling. For a spherical harmonic of degree \(l\), the quantity being measured is weighted by \((1+l(l+1))^{-\sigma/2}\). This is a strict relaxation of the slice estimate in (1) even on compactly supported solenoidal fields. For example, prescribe \(R=f(r)Y_l\) with \(f\) supported in a fixed annulus and \(Y_l\) a real unit \(L^2(S^2)\) harmonic. Take radial velocity \(R/r\) and tangential velocity \((rf)'\nabla_{S^2}Y_l/[r l(l+1)]\). The spherical divergence formula verifies incompressibility, and smoothing reduces every radial-ball test by the same factor. This example only compares the two hypotheses on slices.

Keep the original weight \(w=(2+|y|^2)^{-2/3}\), and set \(H=w(P+|v|^2/2)\), \(f=\sqrt w\,v\) and \(\gamma=(1-2\sigma)/4\). The conjugated double Riesz operator \(g\mapsto w\mathcal R_i\mathcal R_j(w^{-1}g)\) is bounded on \(L^2\) by \(w^2\in A_2\). It is bounded on \(H^1\) by the same estimate, derivative commutation, and \(|\nabla\log w|\le C\). For smooth compactly supported \(g\), differentiate the outer weight and use \(w\nabla(w^{-1}g)=\nabla g-g\nabla\log w\) inside the pressure operator. Interpolation gives boundedness on \(H^{1/2}\). The pressure therefore costs no more fractional regularity than any component of \(f\otimes f\), the input for the conjugated pressure operator. By the fractional Leibniz inequality with Hölder exponents \(6,3\) and the Sobolev embedding \(H^{1/2}\hookrightarrow L^3\) in three dimensions,

\[
\|f_i f_j\|_{H^{1/2}}
\le C(\|f_i\|_6\|(1-\Delta)^{1/4}f_j\|_3+\|f_j\|_6\|(1-\Delta)^{1/4}f_i\|_3)
\le C\|f\|_{H^1}^2\le C(D+E).
\]

Interpolating this pressure and kinetic head bound with (2) gives the flux estimate for \(0\le\sigma\le1/2\). [Grafakos and Oh, Theorem 1](https://grafakos.missouri.edu/preprints/GrafakosOh%20CPDE.pdf)

\[
\|H\|_{H^\sigma(\mathbb R^3)}
\le C\|H\|_2^{1-2\sigma}\|H\|_{H^{1/2}}^{2\sigma}
\le C_\sigma E^\gamma(D+E)^{1-\gamma}.
\]

To implement spherical duality in the flux, the nonnegative self-adjoint polar operator \(A=(1+r^2)^{-1/2}\Lambda_S\) satisfies \(\|AF\|_2\le C\|F\|_{H^1}\). This follows by summing the squares of the rotation generators \(y_i\partial_j-y_j\partial_i\). Interpolating the inclusion \(H^1\to\operatorname{Dom}(A)\), with the graph norm on the domain, gives \(\|A^\sigma F\|_2\le C_\sigma\|F\|_{H^\sigma}\). The spectral formula for \(A\) commutes with radius-dependent factors. Since \(v\cdot\nabla w=-(4/3)wR/(2+r^2)\), the absolute flux on any radial set is bounded by

\[
C_\sigma Q_\sigma E^\gamma(D+E)^{1-\gamma},\qquad
Q_\sigma=\left\|(1+r^2)^{\sigma/2}\frac{\Lambda_S^{-\sigma}R}{2+r^2}\right\|_2,
\tag{9}
\]

where the \(Q_\sigma\) norm is restricted to the chosen set. In particular, radial cutoffs in this estimate do not introduce angular commutators.

At scale \(\sqrt{T-t}\le\ell\le r_0\), (8) bounds \(Q_{\sigma,\rm in}^2\) by \(C_\sigma\varepsilon_\sigma^2\sum_{j\ge0}2^{-(1-2\sigma)j}\), including the inner unit ball in the constant. This follows by summing over dyadic shells after the change \(x=x_0+\ell y\). Absorb the inner contribution using (5) and (9). Use the \(\sigma=0\) estimate from (2)–(3) on the exterior, since the weights act independently on each sphere. The exterior coefficient remains bounded by \(C_{r_0,E_0}\ell^2\), so similarity decay and terminal-cylinder estimates are unchanged.

#### The half-derivative condition

At \(\sigma=1/2\) the dyadic series used for (8) ceases to converge, but (9) still holds with \(\gamma=0\). It follows that there is an absolute \(\varepsilon_{1/2}>0\) for which regularity also holds under the condition

\[
\sup_{t_0<t<T}\int_{B_{r_0}(x_0)}
\frac{\left|\Lambda_S^{-1/2}\big((x-x_0)\cdot u(t,x)\big)\right|^2}
{(\sqrt{T-t}+|x-x_0|)^3}\,dx\le\varepsilon_{1/2}^2 . \tag{10}
\]

In fact after rescaling by \(\ell\), the radial multiplier of \(Q_{1/2,\rm in}^2\) in physical coordinates is comparable to \((\ell+|x-x_0|)^{-3}\). The integral decreases in \(\ell\), so the bound holds at the frozen scale throughout the terminal cylinder. Absorb its entire flux by (5) and use (2)–(3) again outside \(B_{r_0}\).

The unforced periodic-profile test also extends to \(S^{-1}\int_0^S Q_\sigma^{1/\gamma}\ge c_\sigma\) by the same logarithmic energy inequality, whenever \(E,D\) are finite and the weighted identity holds. This includes smooth reciprocal-distance profiles with velocity gradients of order \(r^{-2}\) at infinity. For a rigid rotation satisfying \(\sup|R|\le M\), \(Q_\sigma\) is phase independent and has a positive lower bound. The contribution from degrees \(l\ge L\) is at most \(C_\sigma M(1+L(L+1))^{-\sigma/2}\), by angular orthogonality and the integrable radial factor in (9). Incompressibility removes degree zero on every sphere. Consequently for each such bound \(M\) some finite set of degrees \(1\le l<L(\sigma,M)\) must carry a positive radial signal. For a cyclically symmetric profile, degrees below the symmetry order have only their axisymmetric azimuthal coefficients, so this can constrain the steady radial component separately from the waves.

At the half derivative, a rigid rotation with \(\sup |R|\le M\) has \(Q_{0,|y|>H}\le C M/\sqrt H\). Choose \(H=C_0(1+M^2)\) with the absolute constant \(C_0\) large. The exterior flux can then be absorbed using (2), even though the whole-space \(Q_{1/2}\) may be infinite. The rotated weighted energy is constant, so (9) forces \(Q_{1/2,|y|\le H}\ge c>0\). The contribution to this norm from \(l\ge L\) is at most \(CM(1+\log H)^{1/2}(1+L(L+1))^{-1/4}\), by the same angular orthogonality and a radial integral bounded by \(C(1+\log H)\). In particular degrees below \(C_1(1+M^2)(1+\log(2+M))\) already carry a positive fraction of the lower bound, on a ball of radius \(C_0(1+M^2)\).

#### Recovering radial velocity from toroidal vorticity

The spherical Poisson inversion also makes the radial test accessible from vorticity. For each normalized spherical harmonic of degree \(l\ge1\), let \(v_{lm}\) be the coefficient of vorticity against the \(L^2(S^2)\)-normalized toroidal vector harmonic \((e_r\times\nabla_{S^2}\mathscr H_{lm})/\sqrt{l(l+1)}\). The radial product \(R=r u_r\) satisfies \(-\Delta R=y\cdot\operatorname{curl}\omega\). Its harmonic source is \(-\sqrt{l(l+1)}\,v_{lm}\). In logarithmic radius \(x=\log r\) the bounded Green formula gives

\[
R_{lm}(e^x)=-\frac{\sqrt{l(l+1)}}{2l+1}
\left[\int_{-\infty}^x e^{-(l+1)(x-y)}e^{2y}v_{lm}(e^y)\,dy
+\int_x^\infty e^{-l(y-x)}e^{2y}v_{lm}(e^y)\,dy\right].
\]

The radial boundary conditions are regularity at zero and exclusion of \(r^l\) growth at infinity. For example bounded \(R\) suffices, as does the spatial \(L^2\) condition on \(u\) when the displayed formula defines an \(L^2\) radial velocity. If
\[
M=\sup_{r>0}r^2\big\|\omega_{\rm tor}(r,\cdot)\big\|_{L^2(S^2)}<\infty ,
\]
then orthogonality and Minkowski's inequality give
\(\sup_r\|P_{\ge L}R(r,\cdot)\|_{L^2(S^2)}
\le \tfrac M2(L^{-1}+(L+1)^{-1})\).
In the integrals, vorticity at radii separated by a factor at least \(e^D\) gives an additional factor at most \(e^{-LD}\) in this high-degree estimate. Thus at bounded \(M\) the high spherical degrees of toroidal vorticity have a uniformly small contribution to the radial velocity test. Control of the lower degrees remains necessary. [Spherical Green formula](RadialProfileCertificate.md#a-pressure-free-spherical-harmonic-inverse-in-physical-space)

## Time averages and periodic profiles

Young's inequality can instead be applied to the entire radial term. At any fixed center, denote by \(Q_\ell(t)\) the quantity \(Q\) computed from the physical slice \(\ell u(t,x_0+\ell y)\). In similarity variables this yields

\[
E'(s)+D(s)+cE(s)\le C Q_{\sqrt{T-t(s)}}(t(s))^4 E(s).
\]

For a nonzero exact similarity profile periodic up to a rotation, \(E(s)>0\) and is periodic, because the weight is radial. One can integrate its logarithmic derivative over the period to get \(S^{-1}\int_0^S Q^4\ge c/C\). Strict positivity of \(E\) follows from forward uniqueness on one period if the velocity ever vanishes. In particular an exact rigidly rotating profile has a positive universal lower bound on this radial norm at all phases.

The same necessary bound persists for the nearby continuation equations with free drift \(\partial_s+(1-g)+g y\cdot\nabla\). Their coefficient in (4) changes by \(-(g-1/2)(5w+y\cdot\nabla w)/2\). Since \(|5w+y\cdot\nabla w|\le5w\), (5) leaves a lower margin of at least \(w/64\) for \(|g-1/2|\le1/160\). This supplies a uniform radial test along a family of nonzero periodic profiles in that range, provided it satisfies the unforced continuation equation.

A sufficiently small lower time average of \(Q_{\sqrt{T-t(s)}}(t(s))^4\) in similarity time suffices by integration of the logarithmic energy inequality along a sequence of stopping times. The resulting small one-slice energies give (7). Consequently at a first singularity the lower time average of this radial flux norm is bounded below by an absolute constant.

This gives a necessary amount of radial concentration at every first singularity. It remains to derive any bound of the form (1) for arbitrary admissible initial data or to construct an exact solution that develops and sustains such concentration.

### Measuring the radial flux at energy-maximizing centers

For a classical rapid-decay-data evolution as above, one can select the centers separately on every similarity slice. Put \(\ell(s)=\sqrt{T-t(s)}\) and

\[
E(s,c)=\int_{\mathbb R^3}w(y)|\ell(s)u(t(s),c+\ell(s)y)|^2\,dy,\qquad
E_*(s)=\max_{c\in\mathbb R^3} E(s,c).
\]

At a fixed \(s\), \(E(s,c)\) is continuous and vanishes as \(|c|\to\infty\), by convolution of an integrable kinetic energy density with the bounded decaying weight. If the solution is nonzero, the set \(\mathcal M(s)\) of maximizers is nonempty and compact. Let \(Q_*(s)=\min_{c\in\mathcal M(s)} Q_{\ell(s)}(t(s);c)\), using the same radial norm as in (2) centered at \(c\).

On any compact time interval before \(T\), the bounds of the classical Sobolev flow give uniform moments for (4) at every center. In particular, \(\nabla u\) is bounded in \(L^2\) and \(u\) in \(L^\infty\) there. The pressure in \(L^2\) is bounded by a constant times \(\|u\|_\infty\|u\|_2\), so drift, diffusion and the two fluxes in (4) all give a uniform bound on \(\partial_s E(s,c)\). Thus \(E_*\) is locally Lipschitz. At every \(s\) of differentiability of \(E_*\), and for **each** maximizing \(c\), the forward and backward difference quotients at the fixed \(c\) show \(E_*'(s)=\partial_s E(s,c)\). Consequently the pressure estimate gives, almost everywhere,

\[
E_*'(s)+c_0 E_*(s)\le C Q_*(s)^4 E_*(s)
\]

for absolute \(c_0,C>0\). The norms \(Q_{\ell(s)}(t(s);c)\) are continuous in \((s,c)\) on compact time intervals by strong \(L^2\) continuity and the bounded radial weights. The functions \(E(s,c)\) vanish at spatial infinity uniformly on such intervals by uniform \(L^2\) tails there. Hence the minimizing centers for \(Q_*(s)\) stay in a compact set locally in \(s\), and passing to a subsequence of these centers shows that \(Q_*\) is lower semicontinuous.

If the lower time average of \(Q_*^4\) is strictly below \(c_0/C\), integration gives a sequence \(s_j\to\infty\) with \(E_*(s_j)\to0\). Each of these slices has small frozen-scale energy at every center, as the frozen weight is no larger than a constant multiple of \(w\). The terminal-cylinder argument then gives one uniform bound for the velocity near \(T\) on the whole space. Thus at a finite first singularity there is an absolute positive lower bound for the lower time average of even the smallest radial flux among the energy-maximizing centers. The choice of these centers needs no differentiable trajectory.

### A one-slice signed Lamb moment at a proposed singular point

Fix \(t<T\), a center \(c\) and \(\ell=\sqrt{T-t}\). Let \(r=|x-c|\) and choose the radial test \(\Phi_\ell\) with \(\Phi_\ell(0)=0\) and \(\Phi_\ell'(r)=\arctan(r/\ell)\). Define

\[
 J_\ell(t,c)=-\int_{\mathbb R^3}(u\times\omega)(t,x)\cdot\nabla\Phi_\ell(|x-c|)\,dx.
\]

This is a scale-invariant signed moment and is well-defined on every finite-energy \(H^1\) slice. The bound on \(\nabla\Phi_\ell\) is \(\pi/2\). The identity \(u\times\omega=\nabla(|u|^2/2)-(u\cdot\nabla)u\) gives

\[
 J_\ell(t,c)=\int \left[\left(\frac{\Phi_\ell'}r-\frac{\Phi_\ell''}2\right)|u_r|^2
                   +\frac{\Phi_\ell''}2 |u_{\rm tan}|^2\right]dx.
\]

In the integration by parts use a spatial cutoff first. The extra terms have absolute value bounded by a constant times the exterior \(L^2\) energy divided by the cutoff radius, since the multiplier vector is bounded. They vanish as the cutoff tends to infinity. For every \(r\ge0\), \(\Phi_\ell'(r)/r\ge\Phi_\ell''(r)=\ell/(\ell^2+r^2)\), by averaging the decreasing second derivative. Therefore

\[
 J_\ell(t,c)\ \ge\ \frac\ell2\int_{\mathbb R^3}\frac{|u(t,x)|^2}{\ell^2+|x-c|^2}\,dx .
\]

A single value of \(J_\ell(t,c)\) below \(\varepsilon_{\rm kin}/2\) gives regularity at \((c,T)\), by the one-slice weighted kinetic criterion. In particular every first singular point has a universal lower bound on this signed moment at every preceding slice to which the terminal-cylinder criterion applies. The test uses the divergence of the Lamb vector and retains cancellations in its radial component. [Signed unsmoothed Lamb identity](https://arxiv.org/html/2611.31565v1#S4.SS4)

The local one-slice test can be small even when the full unsigned Lamb norm on that slice is large. For example at fixed \(\ell=1\), take the curl of the compact potential \(a\chi(x)\cos(kx_1)e_3/k\), with a fixed cutoff equal to one on a cube. The velocity has kinetic energy \(O(a^2)\) uniformly in \(k\). The displayed stress formula bounds \(J_1(t,c)\le C a^2\) for every center. On the cube the Lamb vector has magnitude \(a^2 k|\sin(kx_1)\cos(kx_1)|\), so its \(L^1\) norm tends to infinity for every fixed \(a>0\). This compares the hypotheses on slices. It does not give a bound on the signed moment from the initial energy near an arbitrary first singularity.

### A criterion using the evolution of similarity pressure

Assume that the similarity profile about \(x_0\) obeys \(|U(s,y)|\le M/(1+|y|)\) and \(|\nabla U(s,y)|\le M_1/(1+|y|)^2\) uniformly for sufficiently late \(s\). Let \(P\) be the canonical similarity pressure. Under these assumptions a sufficiently small lower time average of

\[
\|\partial_s P+\alpha\,\partial_\phi P\|_\infty
\]

excludes \(x_0\) as a first singular point when the fixed angular speed \(\alpha\) is sufficiently small, with thresholds depending on \(M,M_1\). In particular a zero lower time average of \(\|\partial_sP\|_\infty\) suffices with \(\alpha=0\). The velocity may vary arbitrarily in similarity time subject to these conditions.

Put \(L_0(s)=-\Delta+(U(s)+y/2)\cdot\nabla\), \(C=(Jy)\cdot U\), and \(\mathcal B=\Pi-\alpha C\) with the same notation as in the shifted Bernoulli calculation. In the nonrotating similarity coordinates that product calculation gives \((\partial_s+L_0)C=-\partial_\phi P-2\Omega_3\), so

\[
(\partial_s+L_0)\mathcal B
=-|\Omega|^2+2\alpha\Omega_3+\partial_sP+\alpha\partial_\phi P .
\]

Here \(\mathcal B\) is uniformly bounded, since the pressure is the double Riesz transform of stresses bounded by \(M^2/(1+|y|)^2\) with uniformly bounded first derivatives. Subtract the local stress value in the kernel integral for the pressure, and use the reciprocal-distance bound on its far part. [Shifted Bernoulli calculation](CounterrotatingProfile.md#a-shifted-bernoulli-identity-for-rigid-rotation)

On an interval \([a,b]\) solve \(\partial_s w=L_0(s)^*w\) backward from a probability Gaussian at \(b\). In backward time this is the forward Fokker–Planck equation with drift \(-U(s,y)-y/2\). Its second moment is uniformly bounded by the same Lyapunov inequality as in the stationary case. On each unit transition the removal of the linear drift gives Gaussian lower bounds with constants depending only on \(M\). Hence \(\inf_{|y|\le R}w(s,y)\ge c(M,R)>0\) for \(a\le s\le b-1\). Integrate the shifted equation against \(w\); the adjoint terms cancel. Writing \(e_b=(b-a)^{-1}\int_a^b\int |\Omega|^2 w\), one obtains

\[
e_b\le 2|\alpha|\sqrt{e_b}
+\frac1{b-a}\int_a^b\|\partial_sP+\alpha\partial_\phi P\|_\infty\,ds
+\frac{2\sup|\mathcal B|}{b-a}.
\]

Each integration on a finite time interval can be justified by radial cutoffs and the probability tails. If \(d\) is the lower time average of the pressure term, the upper bound for \(e_b\) along the corresponding sequence is \((|\alpha|+\sqrt{\alpha^2+d})^2+o(1)\). The lower bound on \(w\) supplies late slices with arbitrarily small local enstrophy on \(B_R\) when \(\alpha=d=0\), and with a prescribed small upper bound when \(|\alpha|\) and \(d\) are sufficiently small.

To pass to a velocity condition, first choose a large fixed \(H\) so the exterior frozen weighted energy of \(U\) is small by its reciprocal-distance envelope. In \(B_H\), the Biot–Savart velocity induced by \(\Omega\) outside \(B_R\), \(R\ge2H\), is \(O(M_1/R)\) by the \(r^{-2}\) vorticity bound. The velocity from the inner vorticity has \(L^6\) norm bounded by \(C\|\Omega\|_{L^2(B_R)}\) by the ordinary Sobolev estimate. The harmonic ambiguity vanishes by decay. Choosing \(R\) large and then the local enstrophy threshold small gives the one-slice frozen kinetic energy condition and proves regularity at \(x_0\).

The vorticity adjustment permits a larger comparison rotation when the axial velocity component is small. Add \(2\alpha\Omega_3\) to the shifted quantity in the same nonrotating variables. The axial vorticity equation gives

\[
 (\partial_s+L_0)(\mathcal B+2\alpha\Omega_3)
 =-|\Omega|^2+2\alpha\Omega\cdot\nabla U_3+\partial_sP+\alpha\partial_\phi P.
\]

Use the same backward probability density on an interval \([a,b]\) of length \(L=b-a\). Its absolute entropy in the backward time \(r=b-s\) satisfies

\[
 \frac{d}{dr}\int w\log w=\frac32-\int|\nabla\log w|^2w,
\]

since the drift divergence is \(3/2\). The expectation of \(|y|^2\) and the density supremum are uniformly bounded, by the drift comparison and the fixed-time Gaussian kernel bound. These give a uniform lower and upper bound for the entropy, using the relative entropy with respect to a fixed Gaussian for the lower bound. Thus the average absolute Fisher information is \(3/2+O(L^{-1})\). After integrating the vorticity term by parts using \(\nabla\cdot\Omega=0\), for any spatially constant \(c(s)\) the weighted enstrophy average \(E\) obeys

\[
 E\le 2|\alpha|\sqrt E\left(\frac1L\int_a^b\int (U_3-c(s))^2|\nabla\log w|^2w\right)^{1/2}
       +\frac1L\int_a^b\|\partial_sP+\alpha\partial_\phi P\|_\infty\,ds
       +O\left(\frac{1+|\alpha|}{L}\right).
\]

The last error is the endpoint difference of the shifted quantity against the probability density, bounded using the common velocity and vorticity envelopes. At a first singularity the one-slice and vorticity arguments above bound the left side from below by a fixed positive number for long intervals. Thus simultaneous smallness of the pressure average and \(|\alpha|\sup_{s\in[a,b]}\operatorname{osc}_y U_3(s)\) on sufficiently long late intervals implies regularity. The comparison rates can vary by interval if \(|\alpha|/L\to0\). The proof allows the more precise weighted axial integral in place of the uniform oscillation bound. It uses the component parallel to the chosen rotation axis.

### Motion across the mean invariant density

One can test a long evolving interval without differentiating the pressure. Let \(I=[a,b]\), \(L=b-a\), and \(M_I=L^{-1}\int_I U(s)\,ds\) in the nonrotating similarity frame. Let \(\rho_I\) be the fixed invariant probability density for drift \(-M_I-y/2\). Its Gaussian bounds and absolute Fisher information \(3/2\) are uniform over the reference velocities from the common envelope. Apply the fixed-weight Bernoulli calculation with \(v=U-M_I\). The time derivatives leave endpoint terms instead of canceling exactly. Writing \(E=L^{-1}\int_I\int|\Omega|^2\rho_I\), one obtains

\[
 E \le C\left(\frac1L\int_I\int |v\cdot\nabla\log\rho_I|^2\rho_I\right)^{1/2}
         +\frac{C}{L}.
\]

Indeed the endpoints involve only \(\Pi-P=|U|^2/2+y\cdot U/2\), and the remaining average is the correlation of \(v\cdot\nabla\log\rho_I\) with the Bernoulli fluctuation. The latter is uniformly bounded under the common envelope and spatial derivative bounds. At a singular center \(E\) is bounded below on long late intervals by the local enstrophy criterion and the fixed-ball density lower bound. Hence sufficiently small average motion across the level sets of the invariant density of the mean implies regularity. The test depends only on the velocity slices and the stationary linear diffusion for their mean. The same proof in a comparison rotating frame includes the axial-vorticity term from the previous section, controlled by the axial component times the comparison speed. [Fixed-weight Bernoulli identity](CounterrotatingProfile.md#a-fixed-invariant-weight-for-a-periodic-rotating-profile)

This criterion also works under a uniform temporal Type I velocity cap and a uniform spatial weak \(L^3\) cap, without a pointwise reciprocal-distance envelope. Bounded mild smoothing supplies a uniform first spatial derivative at late similarity slices. The local part of the canonical pressure kernel is bounded after subtracting the stress at its evaluation point. Its far part is bounded by summing the weak \(L^3\) ball estimate for \(|U|^2\) against the degree \(-3\) kernel. Thus \(\Pi\) grows at most linearly, and its \(L^2(\rho_I)\) norm and the endpoint expectations remain bounded by the Gaussian moment. The weak \(L^3\) vorticity lower bound above supplies the same fixed-ball obstruction.

### An approximate short recurrence with the half-turn symmetry

Suppose the evolving similarity trajectory has the common pointwise envelope \(|U(s,y)|\le M/(1+|y|)\) at late times and is invariant at each slice under the half-turn \(R_*\) about the first axis. Write \(G_\vartheta\) for rotation of the spatial and vector coordinates about the vertical axis. If the center is singular, then there are \(S_0,R,\delta>0\) and a late cutoff time such that, for every later slice \(s_0\), every \(0<S\le S_0\), and every angle \(\vartheta\),

\[
 \|U(s_0+S)-G_\vartheta U(s_0)\|_{L^\infty(B_R)}\ge\delta S.
\]

Use \(S_0\) small enough that a nonzero exact profile with an ordinary period at most \(2S_0\) contradicts the short-period stress estimate. The half-turn preserves balls and conjugates \(G_\vartheta\) to \(G_{-\vartheta}\). The relative increment at \(s_0\) and its half-turn transform give \(\|G_{2\vartheta}U(s_0)-U(s_0)\|\le2\|U(s_0+S)-G_\vartheta U(s_0)\|\) on the same ball. [Absolute short-period estimate](WeightedVelocityCertificate.md#a-direct-short-period-bound)

If the inequality failed, take expanding balls, slice times tending to infinity, and increments at most \(S_j/j\) for \(S_j\in(0,S_0]\). After translating those slice times to zero, the trajectories have a locally uniform subsequential limit on each compact similarity interval, together with their first time derivatives. To see this, undo the similarity coordinates about each slice. The physical velocity bounds on compact negative-time slabs give uniform spatial mild smoothing. Pressure-gradient convergence follows by splitting the differentiated stress kernel, using local convergence with two spatial derivatives for the near part and integrability of the differentiated kernel for the far part. The momentum equation gives time-derivative convergence. Passing the projected heat formula to the limit is justified by the common envelope and heat kernel bounds. The limit has the same envelope and half-turn. Its slice at time zero is nonzero, since its frozen kinetic energy has a positive lower bound at a singularity by the one-slice criterion. The tail of that integral is uniformly small outside a large ball, so the lower bound survives local convergence.

Pass to a subsequence with \(S_j\to S_*\) and \(G_{\vartheta_j}\to G_*\). If \(S_*>0\), the limit has \(U_*(S_*)=G_*U_*(0)\). Forward mild uniqueness and equivariance propagate this relative repeat. Its square is an ordinary repeat by the half-turn identity. The future trajectory therefore gives a nonzero exact periodic profile with period \(2S_*\), contrary to the choice of \(S_0\).

If \(S_*=0\), the locally uniform time-derivative convergence gives

\[
 \frac{(G_{\vartheta_j}-I)U_j(0)}{S_j}\ \longrightarrow\ \partial_s U_*(0).
\]

The half-turn identity says that applying \(G_{\vartheta_j}+I\) to this quotient gives a term tending to zero. Thus \(G_*\partial_s U_*(0)=-\partial_s U_*(0)\). Also \(G_*U_*(0)=U_*(0)\) by the zero-order convergence. Autonomy and equivariance give \(G_*\partial_s U_*(0)=\partial_s U_*(0)\), by forward uniqueness or by the equation at the invariant slice. Hence its time derivative is zero and the slice is an exact stationary profile. The envelope and steady Liouville theorem force this slice to vanish. Both cases contradict the frozen kinetic lower bound, proving the one-increment claim.

The same conclusion for rotations about the similarity origin holds with a uniform temporal Type I velocity cap and spatial weak \(L^3\) cap. They give local compactness and a uniform frozen kinetic tail. When durations tend to zero, the limiting bounded weak \(L^3\) slice belongs to \(L^p\) for \(p>3\), sufficient for the steady Liouville theorem. When durations have a positive short limit, the limiting exact relative-periodic profile has a uniform reciprocal-distance envelope by the weak \(L^3\) conversion. Choose \(S_0\) with that envelope bound, using an initial upper period cap of one. [Uniform reciprocal envelope for exact profiles](WeightedVelocityCertificate.md#the-reciprocal-envelope-follows-from-the-two-temporal-and-critical-caps)

### A rigid tangent profile from an approximate one-slice recurrence

Drop the half-turn hypothesis but keep the common envelope. Suppose there are slice times \(s_j\to\infty\), durations \(S_j\downarrow0\), and rotation angles \(\vartheta_j\) with

\[
 S_j^{-1}\|U(s_j+S_j)-G_{\vartheta_j}U(s_j)\|_{L^\infty(B_R)}\longrightarrow 0
 \qquad\text{for every fixed }R.
\]

If the center is singular, there is a nonzero rigidly rotating exact similarity profile in the same envelope. Pass to the same local limit \(V=U_*(0)\ne0\) and let \(G_*\) be a subsequential rotation limit. Then \(G_*V=V\), and the equation gives \(G_*\partial_sU_*(0)=\partial_sU_*(0)\). Let \(P_m\) denote the complex Fourier projection for the action on both spatial and vector coordinates, with convention \(G_\vartheta P_m=e^{im\vartheta}P_m\). The quotient of the rotation increment converges locally to \(\partial_s U_*(0)\), and its \(m\)-th coefficient is

\[
 \frac{e^{im\vartheta_j}-1}{S_j}\,P_mU_j(0).
\]

If \(V\) is axisymmetric, so is its time derivative, by equivariance of the equation. The zero angular coefficient of the quotient is zero, so the derivative vanishes and \(V\) is steady. This contradicts the decay and steady Liouville theorem.

Otherwise choose \(m_0\ne0\) for which \(P_{m_0}V\ne0\). The limiting angle \(\vartheta_*\) satisfies \(e^{im_0\vartheta_*}=1\). The bounded quotient in that sector, tested where its coefficient is nonzero, bounds \(|\vartheta_j-\vartheta_*|/S_j\), with angles represented near \(\vartheta_*\). Pass to a limit \(\beta\) of these signed ratios. For every \(m\) with \(e^{im\vartheta_*}=1\), the derivative coefficient is \(im\beta P_mV\). The other coefficients of both the derivative and \(V\) vanish by the invariance under \(G_*\). Hence \(\partial_s U_*(0)=\beta\mathcal J V\) for the rotation generator \(\mathcal J\). The momentum equation at that slice is exactly the steady equation in the rotating frame of speed \(\beta\). By equivariance \(G_{\beta s}V\) gives a nonzero exact similarity trajectory of that form.

More generally, if \(S_j\) ranges in a sufficiently short bounded interval and tends to a positive \(S_*\), the same limit gives one exact relative repeat \(U_*(S_*)=G_*V\). Forward uniqueness propagates it, and the short relative-period theorem makes the resulting exact profile rigidly rotating. Thus either sequence of approximate short recurrences reduces a putative singularity to the intermediate-speed rigid profile class. The half-turn case above excludes that class for its instantaneous symmetry. [Exact short relative-period reduction](WeightedVelocityCertificate.md#every-sufficiently-short-rotation-period-is-rigid-at-bounded-envelope)

#### Two distinct axes give a regularity test

A nonzero rigid exact profile \(V\) has a unique angular velocity vector. To see this, take its instantaneous similarity derivative \(F(V)=\mathcal J_a V\), where \(\mathcal J_a\) is the generator with angular velocity vector \(a\). If \(\mathcal J_c V=0\) for any nonzero \(c\), equivariance makes \(F(V)\) invariant under the same continuous rotations. Consequently

\[
 0=\mathcal J_c F(V)=\mathcal J_c\mathcal J_a V=\mathcal J_{c\times a} V .
\]

If \(c\) and \(a\) are parallel, then \(F(V)=0\) and the steady theorem gives zero. Otherwise the independent generators \(c\) and \(c\times a\) and their bracket generate all rotations, making \(V\) radial. A smooth decaying radial solenoidal field is zero, by the radial divergence equation. Thus no nonzero \(c\) annihilates \(V\). In particular two angular velocity vectors giving the same derivative must coincide.

Every spatial rotation \(R\) preserving \(V\) also preserves \(F(V)\), hence \(\mathcal J_{Ra}V=\mathcal J_a V\). Uniqueness gives \(Ra=a\), so the stabilizer is a finite cyclic subgroup about the actual rotation axis. At a fixed Type I envelope cap, the bounded allowed speeds and mild compactness also give a uniform ball \(B_R\) and a positive lower bound for \(\|\mathcal J_cV\|_{L^2(B_R)}\) over all unit \(c\) and nonzero rigid profiles. Otherwise choose expanding balls and a sequence with the norm tending to zero. The speed vectors and unit \(c\) have convergent subsequences. The profiles converge on compact sets to a nonzero exact rigid profile by the same scaled compactness and lower velocity bound, and the limit is annihilated by a nonzero \(c\). Thus the Gram matrix of the three generators on this ball is uniformly positive definite within this class. [Bounds on the allowed speeds](https://arxiv.org/html/2607.09619v2#S1)

Suppose there are two approximate one-slice recurrences at the same sequence of late slice times, with possibly different durations both tending to zero, and the two unit axes tend to nonparallel axes. If both increment errors are \(o(S_j)\) on every fixed ball for their respective durations, the same compactness limit works for both. The rotation calculation gives an angular velocity vector along each of those limiting axes. Axes varying with the index can be aligned by convergent changes of frame before taking the corresponding Fourier coefficients. Neither angular velocity can be zero, since that would give a nonzero steady profile. Uniqueness of the vector then contradicts the nonparallel axes. Under the common pointwise envelope such two returns exclude a singularity without assuming a half-turn.

#### A short translated recurrence cannot occur at a singular center

Let \(T_b V(y)=V(y-b)\). Under the same pointwise envelope, a sequence of translated returns \(T_{b_j}U(s_j)\) with errors \(o(S_j)\) on every fixed ball and \(S_j\) in a sufficiently short positive interval excludes a singularity, without a rotation symmetry assumption.

First consider a positive limiting duration \(S\). For the compactness limit \(U_*\), a translation \(b\) in an exact recurrence \(U_*(S)=T_bG_\vartheta U_*(0)\) must be zero, even with a simultaneous rotation. Physical translation invariance and dilation give the exact forward relation \(U_*(s+S)=T_{e^{s/2}b}G_\vartheta U_*(s)\) by uniqueness. After \(k\) periods the accumulated translation is

\[
 d_k=(e^{kS/2}I-R_\vartheta^k)(e^{S/2}I-R_\vartheta)^{-1}b .
\]

If \(b\ne0\), this tends to infinity in length, contradicting the pointwise envelope at the image of any nonzero point of \(U_*(0)\). Thus a pure translated return is an ordinary repeat. In taking this limit the \(b_j\) are bounded, since there is a nonzero velocity point of the limit at time \(S\) and unbounded translations would give velocities tending to zero near it. This nonzero slice follows from the same frozen kinetic lower bound applied at \(s_j+S_j\). The ordinary short-period theorem now gives the contradiction.

If \(S_j\to0\), the same boundedness argument applies at the zero slice \(V\ne0\). Every subsequential limit of \(b_j\) is a translation preserving \(V\), hence is zero by decay. If \(|b_j|/S_j\to\infty\), divide the increment by \(|b_j|\) and use the local \(C^1\) convergence of the velocities. A subsequential unit displacement \(e\) would satisfy \(e\cdot\nabla V=0\), again impossible by decay. Thus pass to \(b_j/S_j\to b\). The time derivative at the limit slice is then \(F(V)=-b\cdot\nabla V\), where \(F\) is the unforced similarity evolution vector field. For fixed \(c\), its translation rule is \(F(T_cV)=T_c F(V)-(c/2)\cdot\nabla T_c V\), by the linear similarity drift. Hence \(T_{-2b}V\) is stationary. It retains a reciprocal-distance envelope with a finite constant, so the steady theorem again gives zero.

#### Rotations and translations in the same approximate return

The same reduction to a rigid tangent profile holds for a single approximate return by any proper Euclidean motion \(g_j=T_{b_j}G_{R_j}\). For durations with a positive short limit, the exact recurrence calculation already forces the limiting translation to vanish. Consider durations tending to zero. As above, \(b_j\) stays bounded and a subsequential limit \(g_*\) preserves the nonzero limit slice \(V\).

Every Euclidean motion \(g=T_bG_R\) preserving this \(V\) propagates by uniqueness as the symmetry \(T_{e^{s/2}b}G_R\) of \(U_*(s)\) for all \(s\ge0\). The frozen kinetic lower bound passes to the limit at every fixed later \(s\). Together with the envelope it supplies points of definite velocity in one fixed ball for all \(s\). If \(b\ne0\), this evolving symmetry takes those points arbitrarily far away while preserving their velocity magnitudes, contradicting the envelope. Hence the entire stabilizer of \(V\) consists of rotations about the similarity origin. It is finite. Otherwise a sequence of nonidentity stabilizer rotations approaching the identity gives a nonzero normalized limiting generator that annihilates \(V\). Forward uniqueness would preserve the resulting axial symmetry and give an axisymmetric Type I singularity, which the axisymmetric theorem excludes. [Axisymmetric estimate, Koch–Nadirashvili–Seregin–Šverák](https://arxiv.org/pdf/0709.3599)

Let \(q\) be the finite order of \(g_*\). The motions \(g_j^q\) approach the identity. The telescoping formula for their action on the zero slices gives

\[
 \frac{(g_j^q-I)U_j(0)}{S_j}\ \longrightarrow\
 \sum_{k=0}^{q-1}g_*^k F(V)=qF(V)
\]

locally. The first convergence uses the one-increment hypothesis and time-derivative convergence, and the equality uses \(g_*\) being a rotation fixing \(V\). If the parameters of \(g_j^q\) in local Euclidean group coordinates were unbounded after division by \(S_j\), normalize them by their length and use local \(C^1\) convergence. Their nonzero limiting generator would annihilate \(V\), yielding a continuous Euclidean stabilizer. This contradicts finiteness. Therefore their divided parameters are bounded, and a subsequence gives \(F(V)=\mathcal J_a V-b\cdot\nabla V\), absorbing \(q\) into the two generators.

For a fixed translation \(c\), the rotational generator on \(T_c V\) differs from \(T_c\mathcal J_a V\) by \(-(a\times c)\cdot\nabla T_c V\). Choose \(c\) with \((a\times c)-c/2=b\), which has a unique solution since \(a\times\cdot\) is skew. The translation rule for \(F\) now gives \(F(T_c V)=\mathcal J_a T_c V\). Thus \(G_{as}T_c V\) is an exact rigid trajectory, using \(G_{as}\) for rotation about \(a\) with angular speed \(|a|\). Forward uniqueness gives \(U_*(s)=T_{-e^{s/2}c}G_{as}T_c V\). The common envelope forces \(c=0\) by the same escaping-point argument. A nonzero singular limit of approximate Euclidean returns therefore has rigid rotation about its similarity origin.

#### The singular time fixes the scale of an approximate return

The one-slice conclusion also allows an arbitrary scaling \(D_\lambda V(y)=\lambda V(\lambda y)\) in the comparison \(g_j=T_{b_j}G_{R_j}D_{\lambda_j}\). In a sequence with local increment errors \(o(S_j)\), the scale factors stay bounded away from zero because their magnitudes multiply a bounded velocity while the returned slice has a nonzero local limit. A point of definite velocity in the returned slice also bounds \(b_j\), by the envelope \(|g_j U_j(0)(y)|\le M/|y-b_j|\). If \(\lambda_j\to\infty\), a point of definite velocity of the initial slice, chosen in a uniform ball, moves under \(g_j\) to a bounded point with magnitude tending to infinity. This contradicts the local return estimate. Thus pass to a finite positive limiting scale.

For a positive limiting duration \(S\), return to physical times \(t_0=-1\) and \(t_1=-e^{-S}\). The exact equality of slices connects the time-\(t_1\) slice with a rigid motion and a physical scale \(\mu=e^{S/2}\lambda\) applied to the time-\(t_0\) slice. Scaling and uniqueness identify the future evolution from \(t_1\) with that transformed physical solution, with time argument \(t_0+\mu^2(t-t_1)\). Its singular time is \(t_1+(0-t_0)/\mu^2=e^{-S}(\lambda^{-2}-1)\). The original limit has singular time zero by its uniform nonzero rescaled kinetic energy and is smooth before then. Equality of the two evolutions up to the earlier singular time forces \(\lambda=1\). The translation then vanishes by the Euclidean recurrence argument, leaving the short relative-period reduction.

For durations tending to zero, the limiting motion \(g_*\) fixes the nonzero bounded slice \(V\). Its scale must be one by comparing the global velocity suprema. It has finite order by the Euclidean stabilizer argument. Passing to that power of \(g_j\) and dividing the group parameters by \(S_j\) works as before. The stabilizer is finite also in the larger group, so a nonzero generator cannot annihilate \(V\). The only new possible term is the generator of scaling, \(\mathcal D V=V+y\cdot\nabla V\). Accordingly \(F(V)=\beta\mathcal D V+\mathcal J_a V-b\cdot\nabla V\) for some constants.

To determine \(\beta\), write \(N(V)=F(V)+\mathcal D V/2\) for the physical evolution vector field, put \(\gamma=\beta+1/2\), and let \(H_\tau\) be the one-parameter similarity motion generated by \(X=\gamma\mathcal D+\mathcal J_a-b\cdot\nabla\). Then \(N(V)=XV\), and physical covariance gives \(N(H_\tau V)=e^{2\gamma\tau}H_\tau N(V)\). Thus \(H_{\tau(t)}V\) solves the physical equation from \(t=-1\) when \(\tau'=e^{2\gamma\tau}\) and \(\tau(-1)=0\). Its velocity supremum is \(\|V\|_\infty/\sqrt{1-2\gamma(t+1)}\) on its forward interval. If \(\gamma>1/2\) it blows up before zero, while if \(\gamma<1/2\) it stays bounded at zero. Both cases contradict uniqueness and the singular time of the limit. Hence \(\beta=0\), and the Euclidean argument again leaves only rigid rotation about the similarity origin.

## Cylindrical radial velocity without axial symmetry


Let \(\mathcal L\) be a fixed line through a proposed singular point \(x_0\), let \(\rho(x)=\operatorname{dist}(x,\mathcal L)\), and let \(u_\rho\) be the component pointing away from \(\mathcal L\). Under the same finite-energy hypotheses, there is an absolute \(\varepsilon_{\rm cyl}>0\) such that \((x_0,T)\) is regular if, for some \(r_0>0\) and all sufficiently late \(t<T\),

\[
\sup_{\sqrt{T-t}\le r\le r_0}
\left(\frac1{r^3}\int_{\rho(x)<r}|\rho(x)u_\rho(t,x)|^3\,dx\right)^{1/3}
\le \varepsilon_{\rm cyl}. \tag{11}
\]

In particular a small uniform \(L^3\) norm of \(u_\rho\) in a fixed infinite tube suffices. The tube condition does not require axial symmetry or bounds on the axial and azimuthal components. The use of the whole tube along \(\mathcal L\) is part of the hypothesis.

Take \(x_0=0\), \(\mathcal L=\mathbb R e_3\), and use the two-dimensional radial weight

\[
W(\rho)=\int_0^{1/4} b^{\alpha-1}(1-4b)^{-\alpha}e^{-b\rho^2}\,db,
\qquad \alpha=3/5 .
\]

The bounds \(W\asymp (1+\rho^2)^{-\alpha}\), \(|W'|/W\le C\rho/(1+\rho^2)\), and \(|\Delta W|\le C W\) follow by splitting the integral at \(b=1/8\) and estimating the same integral with one or two extra powers of \(b\). In particular \(W^{3/2}\in A_{3/2}(\mathbb R^3)\). The weight is constant in the axial direction, and its transverse power at infinity is \(-9/5\), strictly above the lower exponent \(-2\) for this two-dimensional power weight. This can be checked on cubes using the two-dimensional transverse averages for the weight and its reciprocal power.

The same similarity identity (4) now has an exact linear coefficient. Applied to \(e^{-b\rho^2}\), the operator \(-\Delta/2-(1+y\cdot\nabla)/4\) multiplies it by \((2b-1/4)+(b/2-2b^2)\rho^2\). Replace \(\rho^2 e^{-b\rho^2}\) by \(-\partial_b e^{-b\rho^2}\) and integrate by parts. The boundary terms vanish at both ends, and differentiating \((b/2-2b^2)b^{\alpha-1}(1-4b)^{-\alpha}\) gives the resulting coefficient

\[
-\tfrac12\Delta W-\tfrac14(W+y\cdot\nabla W)=\tfrac{2\alpha-1}{4}W=\tfrac1{20}W.
\]

Let \(E=\int W|v|^2\) and \(D=\int W|\nabla v|^2\) in the normalized coordinates. Weighted pressure boundedness in \(L^{3/2}(W^{3/2})\) and interpolation between \(L^2\) and \(L^6\) now give

\[
\|W(P+|v|^2/2)\|_{3/2}\le C\|\sqrt W v\|_3^2
\le C E^{1/2}(D+E)^{1/2}.
\]

Only \(v_\rho\) enters \(v\cdot\nabla W\). The absolute flux is at most \(C Q E^{1/2}(D+E)^{1/2}\) with \(Q=\|\rho v_\rho/(1+\rho^2)\|_3\), and the same estimate holds with the \(Q\) norm restricted to either side of the physical tube. In physical variables at scale \(\ell\), the norm becomes

\[
Q_\ell(t)=\left\|\frac{\ell\rho}{\ell^2+\rho^2}u_\rho(t)\right\|_3.
\]

The inner portion is controlled uniformly for \(\sqrt{T-t}\le\ell\le r_0\) by (11). Indeed the cubes of its shell contributions are bounded by \(C\varepsilon_{\rm cyl}^3 2^{-3j}\) on radii \(2^j\ell\le \rho\le 2^{j+1}\ell\), with the inner tube handled at radius \(\ell\). On the exterior \(\rho\ge r_0\), the unweighted interpolation bound and the physical kinetic energy give

\[
Q_{\ell,\mathrm{out}}(t)^2\le
C\ell^2 r_0^{-2} E_0^{1/2}\|\nabla u(t)\|_2.
\]

Absorb the inner flux and use Young's inequality with the exterior coefficient \(C Q_{\ell,\mathrm{out}}^2\). In similarity time its integral is bounded by \(C r_0^{-2}E_0^{1/2}\int_{t_0}^T\|\nabla u\|_2\,dt<\infty\), since \(\ell^2=T-t\). The energy therefore decays exponentially in similarity time. Because \(\widetilde w(y)\le C W(\rho(y))\), the small single-slice energy test then gives regularity.

For a smooth exact reciprocal-distance profile rotating about \(\mathcal L\), both \(E,D\) are finite and the weighted energy is unchanged by rotation. The weighted inequality implies \(\|\rho v_\rho/(1+\rho^2)\|_3\ge c>0\). The same argument with Young's inequality and the logarithmic derivative of \(E\) gives a lower bound on the period average of the square of this norm for any such exact periodic profile, even when the phases are not rigid rotations. Thus a large spherical radial velocity coming entirely from axial motion cannot by itself support this type of blow-up.

#### One azimuthal derivative and a finite tube

Write \(H=W(P+|v|^2/2)\) and let \(B=(1-\partial_\phi)^{-1}\) act on scalar functions on each azimuthal circle at fixed \((\rho,z)\). Explicitly, \(Bh(\phi)=\int_0^\infty e^{-a}h(\phi+a)\,da\), so \(B\) is contractive in \(L^3\). In place of (11) one may assume smallness of the uniform \(L^3\) norm of \(Bu_\rho(t)\) in the tube. The momentum pressure operator commutes with Cartesian differentiation, so here the stronger pressure bound is

\[
\|H\|_{W^{1,3/2}}\le C(D+E).
\]

In fact, \(\|W\nabla(v_i v_j)\|_{3/2}\le C\|\sqrt{W}v\|_6\|\sqrt{W}\nabla v\|_2\), and \(|\nabla W|\le C W\) controls derivatives hitting the output weight. The kinetic head satisfies the same estimate. On a tube or any set defined using only \((\rho,z)\), integrate by parts in \(\phi\) to express its flux as the pairing of \((1+\partial_\phi)H/(1+\rho^2)^{1/2}\) with \((1+\rho^2)^{1/2}(W'/W) Bv_\rho\). The first factor has \(L^{3/2}\) norm bounded by \(C\|H\|_{W^{1,3/2}}\) since \(|\partial_\phi H|\le\rho|\nabla H|\). The second has \(L^3\) norm bounded by \(C\|\rho Bv_\rho/(1+\rho^2)^{1/2}\|_3\). Rescaling, the latter norm is \(\|\rho Bu_\rho/(\ell^2+\rho^2)^{1/2}\|_3\), at most the unweighted \(L^3\) norm of \(Bu_\rho\) on the same physical set. This flux is absorbed directly into \(D+E\). The region \(\rho\ge r_0\) still uses the previous estimate with no angular smoothing. The resolvent \(B\) suppresses an azimuthal harmonic of order \(m\) by the factor \((1+m^2)^{-1/2}\) in amplitude.

Both the raw test (11) and the smoothed \(L^3\) test can be imposed on a finite tube \(\rho<r_0,\ |z|<h\) if the axis meets the spatial singular set at time \(T\) only at \(x_0\). This axis condition holds for almost every line through \(x_0\). To see this directly, \(\int_0^T\int(|u|^3+|P|^{3/2})<\infty\) follows from the kinetic energy inequality, Sobolev interpolation, and the unweighted pressure estimate. At a singular point the integral on each sufficiently small terminal cylinder is at least \(c r^2\), by \(\varepsilon\)-regularity. A maximal family of disjoint radius-\(r\) balls centered at singular points has cardinality at most \((c r^2)^{-1}\int_{T-r^2}^T\int(|u|^3+|P|^{3/2})\). The balls enlarged by a factor three cover the set. Hence its two-dimensional Hausdorff measure is zero. The radial projection onto directions from \(x_0\) is Lipschitz on each set separated from \(x_0\), so the directions also have zero surface measure.

The spatial singular set is closed and bounded. Boundedness follows by applying \(\varepsilon\)-regularity on cylinders of a fixed radius centered far enough out, using integrability of the same spacetime density. If the axis meets the set only at \(x_0\), take \(h>0\) as in the finite-tube hypothesis and shrink \(r_0\) so the portion \(\rho\le r_0,\ |z|\ge h\) stays a positive distance from the singular set. On that portion \(u\) is uniformly bounded near \(T\), by compactness on bounded sets and the fixed-radius estimate at infinity. The physical kinetic energy tails also go uniformly to zero. Indeed, test the local energy identity with a cutoff equal to one on \(|x|>2R\) and zero on \(|x|<R\). The error is bounded by \(C R^{-2} T E_0+C R^{-1}\int_0^T\int (|u|^3+|P|^{3/2})\), and the initial energy outside radius \(R\) tends to zero.

On the regular portion of the tube with \(|z|\le L\), the cube of the unsmoothed flux norm \(Q_\ell\) is bounded by \(C L\ell^2\sup|u|^3\). This uses the finite transverse integral of \([q/(1+q^2)]^3q\) for \(q=\rho/\ell\). On the remaining portion its cube is at most \(C\sup|u|\int_{|x|>L}|u|^2\). First choose \(L\) large and then \(\ell\) small. This makes the flux on the omitted axial part uniformly small, at the similarity scale and at every sufficiently small frozen scale. It is absorbed using the unsmoothed estimate. Thus the finite-tube assumption suffices at the chosen point without asking for smallness near spatially distant points on the same regular portion of the axis.

#### Time-integrable cylindrical criterion

For any \(3<q<\infty\), let \(p=2/(1-3/q)\). A finite \(L^p_t L^q_x\) norm of \(Bu_\rho\) on the tube near \(T\) also suffices. The same finite-tube localization applies when the axis meets the spatial singular set only at \(x_0\).

In fact \(W^{q'}\in A_{q'}\) for \(q'=q/(q-1)\), and \(1/q'=1/2+1/r\) with \(r=2q/(q-2)\). The pressure derivative estimate now takes the form

\[
\|H\|_{W^{1,q'}}\le
C_q E^{(1-3/q)/2}(D+E)^{(1+3/q)/2}.
\]

For the derivative use the product of \(\|\sqrt W\nabla v\|_2\) and \(\|\sqrt W v\|_r\), with the latter obtained by \(L^2\)-to-\(L^6\) interpolation. The zero-order term has the smaller exponent \(3/(2q)\) on \(D+E\), so it is bounded by the same expression. After integration by parts in the azimuthal coordinate, the flux has this bound multiplied by

\[
Q_{\ell,q}^{\rm in}(t)
=\ell^{1-3/q}
\left\|\frac{\rho}{(\ell^2+\rho^2)^{1/2}} Bu_\rho(t)\right\|_{L^q(\mathrm{tube})}.
\]

Young's inequality leaves the energy coefficient \(C_q(Q_{\ell,q}^{\rm in})^p\). In similarity time \(\ell^2=T-t\), and on a frozen cylinder \(d\theta=dt/\ell^2\). In either case its integrated bound is \(C_q\int\|Bu_\rho(t)\|_{L^q(\mathrm{tube})}^p\,dt\) over the physical interval because \(p(1-3/q)=2\). The same transverse exterior estimate and regular axial exterior absorption apply. This preserves exponential similarity decay and the vanishing full-cylinder energy needed for regularity.

#### Thin angular concentration

The resolvent \(B\) is convolution on each circle with a bounded periodic kernel. In particular
\(\|Bh\|_{L^q_\phi}\le C_q\|h\|_{L^1_\phi}\). If the angular measure of the support of \(h\) on each circle in a tube is at most \(\eta\le 2\pi\), Hölder's inequality gives
\[
\|Bh\|_{L^q(\mathrm{tube})}\le C_q\eta^{1-1/q}\|h\|_{L^q(\mathrm{tube})}.
\]
Thus the smoothed criterion allows the raw radial norm on such a component to grow as angular support shrinks. For instance, split \(u_\rho=f+g\) in the tube. Suppose \(f\) is supported in a moving ball of radius \(a(t)\) whose center has distance \(d(t)>2a(t)\) from the axis. Every circle intersects that ball in a set of angular length at most \(C a(t)/d(t)\). If \([a(t)/d(t)]^{2/3}\|f(t)\|_3\to0\) and the remainder \(Bg\) has uniformly small \(L^3\) norm there, the smoothed endpoint criterion excludes a singularity at \(x_0\) on that axis. This conclusion depends on the radial remainder and the separation of the moving ball from the axis.

## Tangency at one slice does not propagate

The full physical equation for \(R=x\cdot u\) is

\[
(\partial_t-\Delta+u\cdot\nabla)R=|u|^2-x\cdot\nabla P.
\]

A nonzero smooth compactly supported pure azimuthal swirl about the \(x_3\)-axis has \(R=0\) at its initial slice. It vanishes along the axis. If \(\partial_tR\) also vanished identically at that slice, the pressure would satisfy \(\partial_\rho P(\rho\vartheta)=|u(\rho\vartheta)|^2/\rho\) along every ray. The canonical pressure tends to zero at infinity, and the axis ray would force \(P(0)=0\). A ray meeting the nonzero swirl gives a strictly positive integral of \(|u|^2/\rho\), contradicting the same endpoint pressures. Thus radial velocity is generated immediately, and the initial radial norm alone cannot supply the hypothesis over a time interval. Multiplying the swirl by an amplitude multiplies this initial radial generation by the square of the amplitude.
