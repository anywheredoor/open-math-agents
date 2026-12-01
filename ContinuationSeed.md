# An independent axisymmetric continuation seed

Appendix C.3 starts from a forced axisymmetric steady flow near \(g=0.502\), with inward flow along the equatorial plane, an axial jet and swirl that changes sign across the plane. It describes how finite waves are added and how the force is removed. The initial field, forcing coefficients and continuation checkpoints are absent from the public release. The explicit field below reproduces the stated flow directions and satisfies two projected equation moments. A quantitative lower bound on the full force gives a stricter test of this starting field. [Alpöge–Buckmaster, Appendix C.3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

## Field and calibration

Put \(r^2=y_1^2+y_2^2\), \(z=y_3\), \(q=|y|^2\), and \(G(y)=z(-y_2,y_1,0)\). Define

\[
c_h(q)=(1+q)^{-1}+3(1+q)^{-2}+h(1+q)^{-3},\qquad k(q)=(1+q)^{-3/2},
\]
\[
B_h(y)=\operatorname{curl}\bigl(c_h(q)G(y)\bigr)+k(q)G(y),\qquad
W(y)=\frac{A}{\Lambda}B_h(y/\Lambda).
\]

The curl term is solenoidal, and \(k(q)G(y)\) is solenoidal because \(G\cdot y=0\) and \(\operatorname{div}G=0\). In cylindrical coordinates the unscaled field has components \(-r(c_h+2z^2c_h')\), \(rz k\), and \(2z(c_h+r^2c_h')\). On \(-3\le h\le-2\), \(c_h>0\). Hence the radial velocity is inward on the equatorial plane, the axial velocity points away from that plane along the axis, and swirl reverses across the plane. The field is smooth, equivariant under rotation by \(\pi\) about the \(y_1\)-axis, and has a degree \(-1\) leading tail.

Let \(P_\infty\) be the degree \(-1\) tail of \(B_h\), which is independent of \(h\). Define the unscaled renormalized energy \(E(h)\) as the integral of \(|B_h|^2-|P_\infty|^2\), and define \(D(h)=\|\nabla B_h\|_2^2\). The integral formulas give

\[
\begin{aligned}
E(h)/\pi^2&=103/60+(7/16)h+(3/128)h^2,\\
D(h)/\pi^2&=2757/160+(549/160)h+(21/64)h^2.
\end{aligned}
\tag{1}
\]

Both are positive and increasing on \([-3,-2]\). Choosing \(\Lambda^2=4D(h)/E(h)\) matches the necessary renormalized energy balance for an exact stationary profile at \(g=1/2\). For \(g=251/500\) this is a choice of scale for continuation toward \(1/2\). [Energy identity](ProfileTail.md#energy-after-subtracting-the-terminal-tail)

For viscosity one, test the residual \((1-g)W+g(y\cdot\nabla)W-\Delta W+(W\cdot\nabla)W\) against the divergence-free fields

\[
V_{j,\Lambda}(y)=\Lambda^{-1}\left[(1+q)^{-5/2-j}G\right](y/\Lambda),\qquad j=0,1,2.
\]

These moments are unchanged by adding a decaying pressure gradient. After dividing by \(\pi^2 A/\Lambda\), each moment is \(\Lambda^2 a_j(g)+b_j+A c_j(h)\). For the first two,

| \(j\) | \(a_j(g)\) | \(b_j\) | \(c_j(h)\) |
|---|---|---|---|
| 0 | \((8-13g)/96\) | \(7/64\) | \(-1/1920+h/1792\) |
| 1 | \((10-11g)/960\) | \(49/1280\) | \(1/26880+h/4096\) |

Set \(A=-(\Lambda^2a_0+b_0)/c_0\) to vanish on the first test. The second normalized moment is a continuous rational function of \(h\) with opposite endpoint signs on \([-3,-2]\) at both values of \(g\). Thus a common zero of the first two moments exists for each \(g\) shown below. The small script uses exact rational endpoint signs for bisection and bounds the independent third moment on the entire final bracket.

| \(g\) | \(h\), approximately | \(\Lambda\), approximately | \(A\), approximately | Third normalized moment |
|---|---:|---:|---:|---:|
| \(1/2\) | \(-2.6618920\) | \(7.61918\) | \(506.631\) | \(<-1/250\) |
| \(251/500\) | \(-2.7554580\) | \(7.72019\) | \(497.700\) | \(<-1/250\) |

## Integral derivation and a restriction on the seed

The spherical mean of the square of \(\operatorname{curl}(cG)\) at fixed \(q\) is \(2qc^2+(8/5)q^2cc'+(8/15)q^3(c')^2\). Its vorticity is \(-(4qc''+14c')G\), using \(\Delta G=0\) and the homogeneity of \(G\). The poloidal and toroidal contributions are orthogonal in both energy and vorticity. For a solenoidal field with square-integrable gradient, the gradient and curl have equal \(L^2\) norms. These formulas and \(\langle|G|^2\rangle=2q^2/15\) give (1) by radial integration.

For the nonlinear term the toroidal component of \((B_h\cdot\nabla)B_h\) is \(2rz(r^2-2z^2)(c_h'k-c_h k')\). Pairing it with the toroidal test and taking its spherical mean uses \(\langle r^2z^2(r^2-2z^2)\rangle=-4q^3/105\). Each radial integral is \(\int_0^\infty \rho^{2j}(1+\rho^2)^{-m}\,d\rho=\tfrac12\mathrm B(j+1/2,m-j-1/2)\), a rational multiple of \(\pi\) for the integers here.

There is a restriction on simpler choices of the stream function. Replace \(c_h\) by \((1+q)^{-1}+\sum_{n\ge2}d_n(1+q)^{-n}\) with finitely many nonnegative \(d_n\), and keep the same swirl. The first test can vanish at positive amplitude only when its nonlinear coefficient is negative. The ratio of the nonlinear coefficients for the second and first tests for the leading \(n=1\) term is \(1/4\). For each \(n\ge2\), the first coefficient is positive and the ratio is \((n+1/2)/(n+5)>1/4\) by the beta recurrence. Consequently the combined ratio is at most \(1/4\) whenever the combined first coefficient is negative. After amplitude calibration the second moment is then bounded below by \(\Lambda^2(a_1-a_0/4)+(b_1-b_0/4)>0\) for \(1/2\le g\le251/500\). A signed core correction permits both moments to vanish and retains the flow directions above.

The third residual rules out treating the calibrated field as an unforced steady solution. [Reproduce the exact arithmetic](axisymmetric_seed.py)

## A lower bound that includes every test mode

Any single-valued pressure has azimuthal derivative of mean zero on each circle. Since the trial field is axisymmetric, the azimuthally averaged toroidal residual is therefore a lower bound on the full \(L^2\) force, by Jensen's inequality. Write \(x=z^2/q\) and use unscaled coordinates inside the profiles. The toroidal residual, with the factor \(A/\Lambda^3\) removed, has the form

\[
rz\,[B_0(q)+B_1(q)(1-3x)],\qquad
B_1(q)=Aq(1+q)^{-11/2}\left[(1+q)^2-3(1+q)-3h\right].
\]

Here \(B_0\) contains the drift and viscous terms. In the spherical mean weighted by \(x(1-x)\), the mean of \(1-3x\) is \(-2/7\), and its unnormalized variance is \(16/245\). Dropping the mean contribution bounds the squared force from below by \((A^4/\Lambda^3)\pi^2 J(h)\), where \(J(h)\) is \(16/245\) times the normalized radial integral of \(q^5(1+q)^{-11}[(1+q)^2-3(1+q)-3h]^2\). Normalization here means \(4/\pi\) times the integral in \(d\rho\). The bracket in the integrand is positive for \(h<-3/4\) and is decreasing in \(h\), so the upper endpoint of the validated \(h\) bracket gives a lower bound on \(J\). The rational calculation proves that at \(g=1/2\) the force required by the calibrated field exceeds \(1860\) in \(L^2\), and exceeds its gradient \(L^2\) norm. This bound holds for every pressure gauge.

## Correcting the tail at the continuation parameter

The original trial field at \(g=251/500\) has a stronger obstruction. Its degree \(-1\) toroidal tail leaves a leading drift residual \((1-2g)W_\phi\), which is outside \(L^2\). The other toroidal terms are \(O(|y|^{-3})\). The same azimuthal averaging argument shows that no pressure can give this original field an \(L^2\) force there. The two fitted moments alone missed that obstruction.

To remove it, shift all powers in \(c_h\) and \(k\) by \(\epsilon=-1/251\). More explicitly, replace every \((1+q)^{-b}\) by \((1+q)^{-b-\epsilon}\), and use the same shift for the toroidal test powers. The new leading tail is homogeneous of degree \(-249/251=-(1-g)/g\), so its drift coefficient vanishes. Smoothness and the flow directions persist. The residual is now in \(L^2\), since the remaining drift and diffusion decay at least as \(|y|^{-2-249/251}\) and the convective term decays at least as \(|y|^{-1-2(249/251)}\).

On this corrected family the renormalized drift work is \((1-5g/2)E\). This follows by applying the drift to \(|W|^2-|H|^2\), with \(H\) the homogeneous tail, and integrating by parts. The boundary integrals vanish since this difference is \(O(|y|^{-2-2(249/251)})\) at infinity and is locally integrable at zero with the corresponding power bound. The calibration therefore uses \(\Lambda^2=D/[(5g/2-1)E]\). The normalized first moment still determines \(A\) and the normalized second still has a certified sign change over \([-2.71,-2.68]\). Applying the same angular variance bound with the corrected powers proves that every such calibrated root requires force exceeding \(1600\) in \(L^2\), and exceeding \(94\%\) of its gradient \(L^2\) norm. Both are lower bounds after any pressure correction. This leaves a substantial residual even after the tail mismatch is removed.

The shifted radial integrals are enclosed with rational arithmetic. For convergent exponents the integral is expanded to second order around an integer exponent using the integer and half-integer digamma and trigamma values. For an exponent \(b\) with \(0<a-b<1\), where \(a=j+1/2\), the integral with its leading power subtracted is \(-b/(a-b)\) times the convergent integral at \(b+1\). This follows by writing \((1+x)^{-b}-x^{-b}=-b\int_0^1(x+t)^{-b-1}\,dt\) and scaling \(x=ty\). The Taylor remainder for the convergent integral is bounded by splitting at \(\rho=1\) and using \(\log(1+\rho^2)\le1+2\log\rho\) on the exterior. The resulting rational intervals enclose the signs and force bounds without integrating on a mesh. [Special-function formulas](https://dlmf.nist.gov/5.15) · [Reproduce the shifted-power calculation](corrected_axisymmetric_seed.py)

## Changing the angular dependence of the swirl

To isolate the swirl correction, freeze the corrected poloidal field at the nearby rational values \(h=-27/10\), \(\Lambda^2=53\), \(A=459\), and \(g=251/500\). This comparison uses those parameters in all three fields. Set \(\zeta=z^2\) and replace \(k(q)\) in the swirl by a function \(s(q,\zeta)\). The six correction terms are \(\zeta^j(1+q)^{-\gamma-n-j}\) with \(1\le n\le2\), \(0\le j\le2\), and \(\gamma=3/2-1/251\). They decay faster than the original swirl and preserve its tail.

In the base coordinates let \(p=P_r/r\), \(u=P_z/z\) for the dimensionless poloidal components. At the same normalization as above, the toroidal equation is linear in the swirl amplitude function \(s\). Dividing its residual by \(rz\) gives

\[
\begin{aligned}
&\Lambda^2[(1+g)s+2g(qs_q+\zeta s_\zeta)]\\
&\quad-4qs_{qq}-8\zeta s_{q\zeta}-4\zeta s_{\zeta\zeta}-14s_q-6s_\zeta\\
&\quad+A[2p(s+(q-\zeta)s_q)+u(s+2\zeta(s_q+s_\zeta))].
\end{aligned}
\]

The diffusion line uses \(\Delta(sG)\) with the harmonic polynomial vector \(G\) defined above. In the poloidal radial equation, the swirl contributes the centrifugal term \(-s^2\zeta r A\) in the same dimensionless normalization. The poloidal axial equation is independent of the swirl.

A six-term least-squares fit to the toroidal equation cuts its residual norm to less than \(40\%\) of the original. The minimum force over all pressures increases because the centrifugal term changes. A line search along the same direction for the **full force** selects a gain of \(-11\) for comparison. That choice strengthens the swirl while preserving the reversal across the equator. Specifically, write its relative correction direction as \(t a(x)+t^2 b(x)\) with \(t=1/(1+q)\), \(x=\zeta/(1+q)\) and \(t+x\le1\). All coefficients of \(b\) are nonnegative, and the cubic \(a(x)+(1-x)b(x)\) has strictly negative Bernstein coefficients on \([0,1]\). Thus a negative gain keeps the swirl multiplier positive.

| Field | Certified interval for normalized squared minimum force |
|---|---:|
| Original swirl | \([185900,186100]\) |
| Fit to the toroidal equation | \([190200,190400]\) |
| Fit evaluated against the full force, gain \(-11\) | \([111000,111300]\) |

The normalizing factor for squared physical force is \(A^2\pi^2/\Lambda^3\). The last field reduces the minimum force norm by more than \(22\%\) and still requires a force norm above \(24000\) in \(L^2\). The upper bounds use explicit pressure gradients fitted from a finite basis. The lower bounds combine the toroidal norm with the pairing against a concrete solenoidal poloidal test field, obtained as the curl of an azimuthal potential. Cauchy–Schwarz bounds the projection from below by the squared pairing divided by the squared norm of that test. Angular integration is exact. Radial integrals with a shared fractional shift in the exponent are reduced by beta recurrences to a single interval before summation, which controls cancellation in the residual norm. The least-squares solves select rational coefficients. The final inequalities use rational enclosures with those coefficients fixed. [Reproduce the Galerkin fits and force bounds](swirl_galerkin.py)

The large remaining force isolates a limitation of holding this poloidal field fixed. The calculation has not located the authors' small-force starting field or verified a rotating-wave instability.

## Joint fit of the poloidal flow and swirl

Starting from the gain \(-11\) trial, the next calculation varies both the azimuthal vector potential and the swirl. It uses nine faster-decaying terms in each, with \(1\le n\le3\) and \(0\le j\le2\). For the potential these are \(\zeta^j(1+q)^{-1-\epsilon-n-j}\), and for the swirl they are \(\zeta^j(1+q)^{-\gamma-n-j}\). The base scaling and amplitude stay at \(\Lambda^2=53\), \(A=459\). The corrected outer exponent carries over to every candidate. The two fitted projected moments from the initial calibration are no longer imposed.

The residual is quadratic in the eighteen coefficients. Its directional derivative is therefore exactly the centered difference with opposite unit shifts, applied to the polynomial residual. A Gauss–Newton iteration uses these directions with a finite pressure projection on a small quadrature grid. The grid serves only to select coefficients, which are rounded to rationals. Independent integral bounds use the pressure trial and solenoidal test method above. Bernstein coefficient checks prove the equatorial inflow, outward axis jet and swirl reversal for the resulting field over the whole half-plane.

The certified minimum force norm is between \(4200\) and \(4350\) in \(L^2\), compared with a lower bound above \(24000\) for the starting field. It still exceeds twice the joint trial's gradient \(L^2\) norm. This identifies a substantially lower-force axisymmetric candidate and quantifies how far it remains from the unforced equation. [Reproduce the joint fit and force bounds](joint_seed_fit.py)

## An energy check at azimuthal wave number 19

For the joint trial made stationary by its residual force, a solenoidal perturbation \(v\) with square-integrable velocity and gradient has the following instantaneous linearized energy identity at viscosity one:

\[
\frac12\frac{d}{ds}\|v\|_2^2
= (5g/2-1)\|v\|_2^2-\|\nabla v\|_2^2-\int v^T\nabla W\,v.
\]

The pressure and transport by the solenoidal base have zero pairing. The dilation term contributes \(3g\|v\|_2^2/2\), in addition to the coefficient \(-(1-g)\|v\|_2^2\) from the linear drift. Symmetrization of \(\nabla W\) does not change the last quadratic form.

For each integer \(b=10,\ldots,17\), take the two perturbations that are curls of vertical potentials with scalar parts \(r^{19}(1+q)^{-b}\cos(19\phi)\) and \(r^{19}z(1+q)^{-b-1/2}\sin(19\phi)\). Form the energy matrix on each pair. The different phases and the second potential's odd vertical parity retain a swirl shear cross term. In the horizontal components, the off-diagonal strain coefficient is \(\partial_r W_\phi-W_\phi/r\), and both diagonal components use the poloidal flow. For the viscous pairing one can integrate \(|\operatorname{curl}v|^2\), since \(v\) is solenoidal. Azimuthal integration leaves the same normalized beta integrals used for the force bounds, with additional angular weights \(x^j(1-x)^{18}\), \(x=z^2/q\).

Rational interval determinants show that viscosity and base strain together dissipate energy on each tested pair. With the dilation term included, seven pairs still dissipate, and the \(b=10\) pair contains a growing direction. This probes instantaneous energy on those two-dimensional subspaces. Exponential instability and a periodic orbit would require further evidence. [Reproduce the wave energy check](wave_energy_probe.py)

## Adding vertical velocity to the wave-number-19 trials

Add curls of azimuthal potentials \(r^{20}f e_\phi\), with \(f=(1+q)^{-b}\cos(19\phi)\) or \(f=z(1+q)^{-b-1/2}\sin(19\phi)\). These perturbations have radial and vertical velocity. In coordinates \(q=r^2+z^2\), write \(D_z=2z\partial_q+\partial_z\), where \(\partial_z\) in the second term holds \(q\) fixed. The curl is

\[
\operatorname{curl}(r^{20}f e_\phi)
=-r^{20}D_z f\,e_r+r^{19}(21f+2r^2\partial_q f)e_z.
\]

All eight single even-in-\(z\) azimuthal-potential trials with \(b=11,\ldots,18\) dissipate energy, including dilation. The mixed trial uses both phases of the vertical potentials with \(b=10,12,15,19\), and both phases of the azimuthal potentials with \(b=11,13,16,20\), with vertical parity paired with phase as above. In the expression \((2\|v\|_2^2)^{-1}d\|v\|_2^2/ds\), one rounded rational horizontal-only combination has certified rate in \([0.0778705,0.0778706]\), and one mixed combination has certified rate in \([0.1020643,0.1020645]\). In both cases the rate is below the dilation contribution \(0.255\). The new calculation includes the two strain cross terms with a vertical component and retains \(\|\nabla v\|_2^2=\|\operatorname{curl}v\|_2^2\).

A finite matrix in a mass-orthonormal basis selects coefficients, and the rounded combinations are independently integrated using rational bounds. Products in the mixed strain terms use both integer and half-integer beta recurrences. The half-integer anchor has value \(4/\pi\) at zero exponent shift and its first two logarithmic derivatives there are \(2\log 2-2\) and \(4-\pi^2/3\). A third-derivative bound on the integral controls the Taylor error. These intervals prove instantaneous rates for two explicit perturbations. The linearized operator also has transport and antisymmetric strain terms, so locating an unstable eigenvalue requires a test on that full operator. [Reproduce the mixed calculation](vertical_wave_probe.py)
