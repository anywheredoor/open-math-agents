# A certificate for eigenvalues of the linearized similarity equation

Consider the joint axisymmetric trial \(W\) with its force held fixed, in the continuation variables with \(g=251/500\). The full linearized mild equation on complex homogeneous \(H^1\) includes advection by \(W\), stretching and pressure projection. An eigenvalue with positive real part would establish linear instability of this forced trial in that space. Following an unstable mode to an unforced periodic profile is a separate step. [Axisymmetric trial and energy calculations](ContinuationSeed.md)

## Compact integral equation

Write \(H=\dot H^1_\sigma(\mathbb R^3;\mathbb C^3)\), with the \(L^6\) representative and the norm \(\|v\|_H=\|\nabla v\|_2\). All statements below can be restricted to the azimuthal sector \(H_m\) with respect to the simultaneous rotation of space and vector components. Let \(\nu>0\), assume \(W\in H\) is axisymmetric, and put

\[
\begin{aligned}
L_0 v &=\nu\Delta v-g y\cdot\nabla v-(1-g)v,\\
F_W(v)&=(W\cdot\nabla)v+(v\cdot\nabla)W,\\
a(t)&=e^{-gt},\qquad
\tau(t)=\frac{1-e^{-2gt}}{2g},\qquad \rho=1-3g/2 .
\end{aligned}
\]

Then \(S(t)f=e^{-(1-g)t}(e^{\nu\tau(t)\Delta}f)(a(t)y)\) is the semigroup of \(L_0\), as follows by differentiation on smooth inputs and extension on \(H\). Dilation of the gradient gives \(\|S(t)\|_{H\to H}\le e^{-\rho t}\). For \(f\in L^{3/2}\), Young's inequality gives

\[
\|S(t)\mathbb P f\|_H
\le e^{-\rho t}(\nu\tau(t))^{-3/4}\|\nabla G_1\|_{6/5}\|f\|_{3/2},
\qquad \|F_W\|_{H\to L^{3/2}}\le2C_{\rm Sob}\|W\|_H .
\]

Here \(G_1\) is the heat kernel at time one, and the Leray projector has norm one on \(L^2\) and commutes with the heat kernel and homogeneous dilation. Thus for \(\Re\lambda>-\rho\) the integral

\[
K(\lambda)v=-\int_0^\infty e^{-\lambda t}S(t)\mathbb P F_W(v)\,dt
\]

defines an analytic operator on \(H_m\). The bound has an integrable \(t^{-3/4}\) singularity at zero and exponential decay at infinity on each compact subregion. The same bound with additional factors \(t^j\) justifies differentiation under the integral.

The equation \(v=K(\lambda)v\) for \(v\ne0\) is equivalent to the mild linearized equation having the solution \(e^{\lambda t}v\). For the forward implication split the integral at \(t\), and identify its tail as \(e^{-\lambda t}S(t)K(\lambda)v\) using the semigroup property. The resulting identity, multiplied by \(e^{\lambda t}\), is Duhamel's formula. For the reverse implication use that formula at \(t\), divide by \(e^{\lambda t}\) and send \(t\) to infinity. The homogeneous term tends to zero by the \(H\) bound for \(S(t)\). For this trial \(\rho=247/1000\).

## Approximating the full operator

Let \(\Omega\) be a bounded region whose closure lies in \(\Re\lambda>-\rho\), and set \(d=\inf_{\lambda\in\bar\Omega}(\rho+\Re\lambda)>0\). For a smooth radial cutoff use \(W_R=W\chi(y/R)\), where the cutoff is one on the unit ball and vanishes outside the ball of radius two. Use \(\dot H^1\) for the gradient norm without the solenoidal restriction. The replacement in the operator costs at most

\[
2C_{\rm Sob}\|W-W_R\|_{\dot H^1}\|\nabla G_1\|_{6/5}
\int_0^\infty e^{-dt}(\nu\tau(t))^{-3/4}\,dt .
\]

For the explicit trial the difference norm is \(O(R^{1/2-249/251})\) by the bounds on its velocity and gradient. The source \(F_{W_R}(v)\) is supported in \(B_{2R}\). Its cutoff velocity may have nonzero divergence, since the integral projects the source at the output. Omitting \(t<\varepsilon\) and \(t>T\) then costs at most

\[
2C_{\rm Sob}\|W_R\|_{\dot H^1}\|\nabla G_1\|_{6/5}
\left(4\nu^{-3/4}e^{3g\varepsilon/2}\varepsilon^{1/4}
       +\frac{e^{-dT}}{d(\nu\tau(T))^{3/4}}\right).
\]

Use the kernel \(\mathcal O_s\) of \(e^{s\Delta}\mathbb P\) on \([\varepsilon,T]\). The operator \(A(t)=S(t)\mathbb P\) on the localized source has kernel \(e^{-(1-g)t}\mathcal O_{\nu\tau(t)}(a(t)y-z)\). Replacing \(z\) by a spatial cell representative within distance \(h\) changes the norm from \(L^{3/2}(B_{2R})\) to \(H\) by at most

\[
h\,|B_{2R}|^{1/3}e^{-\rho t}\|\nabla^2\mathcal O_{\nu\tau(t)}\|_2 .
\]

This follows from the \(L^2\) translation bound for the kernel gradient followed by Hölder's inequality on the source support. For time sampling, differentiating the kernel gradient gives the following bound on \(\|A'(t)\|_{L^{3/2}(B_{2R})\to H}\), with \(s=\nu\tau(t)\):

\[
|B_{2R}|^{1/3}e^{-\rho t}\left(
\|\nabla\mathcal O_s\|_2+\nu a(t)^2\|\partial_s\nabla\mathcal O_s\|_2
+g\||x|\nabla^2\mathcal O_s\|_2+2gR\|\nabla^2\mathcal O_s\|_2\right).
\]

The last two terms use \(a(t)y=z+(a(t)y-z)\) in the differentiated kernel. The weighted norm is finite by Plancherel, since a Fourier derivative of the degree-two spatial symbol times its Gaussian is \(O(|\xi|)\) at zero and rapidly decays at infinity. On each time interval sample \(A\) at one time and replace that sample by its spatial cell operator. The integral of \(e^{-\lambda t}\) on each interval is retained exactly. Integrating the two kernel error bounds against \(2C_{\rm Sob}\|W_R\|_{\dot H^1} e^{-\Re\lambda t}\) gives a bound for these changes in \(K(\lambda)\). Projection onto \(H_m\) is orthogonal on \(H\), preserves \(K(\lambda)\) on its sector, and can be applied to the samples. The resulting analytic finite-rank family \(K_N(\lambda)\) has a fixed finite-dimensional range space \(E\) independent of \(\lambda\). All errors tend to zero uniformly on \(\bar\Omega\) by first taking the spatial and time cutoffs and then refining the spatial and time meshes. This also proves compactness of \(K(\lambda)\).

## A finite matrix test on a contour

Take \(\Omega\) to have a simple positively oriented boundary \(\Gamma\). Suppose a chosen approximation satisfies

\[
\delta=\sup_{\lambda\in\bar\Omega}\|K(\lambda)-K_N(\lambda)\|<1,\qquad
\sup_{\lambda\in\Gamma}\|(I-K_N(\lambda))^{-1}\|\,\delta<1 .
\]

The determinant of \(I-K_N(\lambda)\) restricted to \(E\) is then nonzero on \(\Gamma\). If its winding number there is positive, there exists \(\lambda\in\Omega\) with \(v=K(\lambda)v\) for some nonzero \(v\in H_m\).

To prove this, let \(K_\theta=K_N+\theta(K-K_N)\). On \(H_m=E\oplus E^\perp\) the lower-right block of \(I-K_\theta\) differs from the identity by at most \(\delta\). Its analytic inverse on \(\bar\Omega\) gives a Schur complement on \(E\). On \(\Gamma\), the second inequality gives invertibility of \(I-K_\theta\) for every \(\theta\in[0,1]\) by the Neumann series. The determinant of the Schur complement is therefore a homotopy of nonvanishing functions on \(\Gamma\). At \(\theta=0\) it is the finite approximation's determinant. At \(\theta=1\) its positive winding implies a zero inside by the argument principle. A nonzero vector in the kernel of the Schur complement extends to a kernel vector of \(I-K(\lambda)\) by solving the lower block equation.

If \(K_N=A B(\lambda)\) with \(A:\mathbb C^N\to H_m\) and \(B(\lambda):H_m\to\mathbb C^N\), one can compute the determinant as \(\det(I-B(\lambda)A)\). The full inverse norm is bounded by \(1+\|A\|\|(I-B(\lambda)A)^{-1}\|\|B(\lambda)\|\) from the finite-rank inverse identity. This gives a sufficient test from finite matrix bounds and the spatial and time approximation errors. No contour and numerical winding have been certified for the trial.

## Wave-number-19 Galerkin calculation

Use the solenoidal trial functions from the energy calculation as tests and trial vectors in \(L^2\). For these particular functions the pressure pairing vanishes. In unscaled coordinates \(x=y/\Lambda\), the dimensionless base is \(B=(rp,rzs,zu)\) in the cylindrical frame and the physical base is \((A/\Lambda)B\). With indices \(i,j\) for test \(v_i\) and trial \(v_j\), the projected eigenproblem is \(L c=\lambda M c\), where \(M_{ij}=\langle v_i,v_j\rangle\) and

\[
L_{ij}=-(1-g)M_{ij}-g\langle v_i,x\cdot\nabla v_j\rangle
-\Lambda^{-2}\bigl(\langle\operatorname{curl}v_i,\operatorname{curl}v_j\rangle
+A\langle v_i,(B\cdot\nabla)v_j+(v_j\cdot\nabla)B\rangle\bigr).
\]

Here \(\nu=1\), \(\Lambda^2=53\) and \(A=459\). The transport and stretching terms include derivatives of the cylindrical basis vectors. The interval calculation checks entries of the symmetric part against the separate energy formula. To enlarge the original 16-dimensional mixed span, multiply the scalar part of selected potentials by \(z^2/(1+q)\) before taking their curls. The 20-dimensional span adds four such horizontal-velocity modes. Its enlargement to dimension 24 adds four such modes with vertical velocity.

| Space | Numerical eigenvalue with greatest real part and nonnegative imaginary part |
|---|---:|
| 8 horizontal-velocity modes | \(0.05910+0.38991i\) |
| 8 mixed modes using the two lowest powers of each parity and potential type | \(-0.08545+0.32306i\) |
| 16 mixed modes | \(-0.04877+0.30704i\) |
| 20 mixed modes | \(-0.00602+0.26805i\) |
| 24 mixed modes | \(0.03446+0.78957i\) |

Another pair in the 20-dimensional span lies near \(-0.04019\pm0.77815i\). The difference between the 20- and 24-dimensional spectra calls for controlling the omitted modes before attributing the positive real part to an eigenvalue of the PDE. [Reproduce the finite matrices and eigenvalue estimates](rotating_wave_probe.py)

For a finite disk certificate, use approximate right eigenvectors to select a rational coordinate matrix \(S\) and a rational approximate inverse \(P\) to \(MS\). Form \(C=PMS\), \(G=PLS\), and a real block diagonal \(D\) with blocks \(\bigl[\begin{smallmatrix}a&b\\-b&a\end{smallmatrix}\bigr]\) for approximate conjugate pairs \(a\pm ib\). All intervals for \(C-I\) and \(G-CD\) can be evaluated using the beta integrals of the energy calculation. If \(\|C-I\|_F\le\alpha<1\) and \(\|G-CD\|_F<(1-\alpha)\varepsilon\), then \(M^{-1}L\) is similar to \(C^{-1}G\) and the latter differs from the normal matrix \(D\) by less than \(\varepsilon\) in operator norm. A disk of radius \(\varepsilon\) around a simple center of \(D\), separated by more than \(2\varepsilon\) from all other centers, retains one eigenvalue. On the disk boundary \(\|(\lambda I-D)^{-1}\|\le1/\varepsilon\), so the Neumann series keeps the determinant nonzero as the perturbation is introduced. The argument principle gives the count.

The rational script certifies radii \(0.002\) for the spectra in dimensions 16 and 20. The union of the disks about their respective centers lies strictly in the left half-plane. In dimension 24 the script certifies radius \(0.0013\) and a simple conjugate pair with real part in \((0.0331,0.0358)\) and imaginary part of magnitude in \((0.7882,0.7909)\). This resolves the sign difference for the finite matrices. The contour test for \(K(\lambda)\) remains unapplied. [Reproduce the rational finite-matrix check](rotating_wave_probe.py)

The far-field dilation equation \((\lambda+1-g)v+g y\cdot\nabla v=0\) allows a homogeneous tail of exponent \(\gamma=(1-g+\lambda)/g\), with \(v\) proportional to \(|y|^{-\gamma}\). For the 24-dimensional candidate \(\Re\gamma\) is close to \(1.06\). If an eigenfunction has this tail with a nonzero angular coefficient and faster-decaying diffusion and projected convection, the tail lies in the homogeneous gradient space and is outside \(L^2\). The trial functions in the finite calculation are all in \(L^2\). A Galerkin calculation designed to represent such a tail can instead use \(\langle\nabla v_i,\nabla v\rangle\), in which the pressure drops out by pairing its gradient against \(-\Delta v_i\).

## Galerkin calculation in homogeneous \(H^1\)

Use \(M^{(1)}_{ij}=\langle\operatorname{curl}v_i,\operatorname{curl}v_j\rangle\) and set \(f_i=-\Delta v_i=\operatorname{curl}\operatorname{curl}v_i\). With the same physical scaling, the generator matrix in this norm is

\[
L^{(1)}_{ij}=-(1-g)M^{(1)}_{ij}-g\langle f_i,x\cdot\nabla v_j\rangle
-\Lambda^{-2}\bigl(\langle f_i,f_j\rangle
+A\langle f_i,(B\cdot\nabla)v_j+(v_j\cdot\nabla)B\rangle\bigr).
\]

For the diagonal checks, integration by parts gives \(\langle f_i,v_i\rangle=M^{(1)}_{ii}\) and \(\langle f_i,x\cdot\nabla v_i\rangle=-M^{(1)}_{ii}/2\). These identities also hold for the slower trial tails below. The symmetric dilation coefficient in this norm is therefore \(-\rho=-0.247\).

Use the same first 24 potentials as in the \(L^2\) calculation. Enlarge the basis by lowering \(b\) to \(19/2\) for the vertical potentials and \(10\) for the azimuthal potentials, with the same cosine and sine parities. The velocities of these slow modes have order \(|x|^{-1}\) in fixed generic directions. In the 32-dimensional span add four more slow modes using the multiplier \(z^2/(1+q)\) on their potentials. All fields have finite gradient norm. This allows slower algebraic decay, with no imaginary exponent in the radial power.

| Dimension | Estimated eigenvalue with greatest real part and nonnegative imaginary part |
|---|---:|
| 16 | \(-0.98166+0.72836i\) |
| 24 | \(-0.84075+2.69074i\) |
| 28 | \(-0.29219+0.09787i\) |
| 32 | \(-0.30160+0.06600i\) |

Rational spectral disks of radius \(0.04\) give strictly negative real parts for the complete finite spectra in dimensions 24, 28 and 32. In each case the union of the disks lies strictly to the left of \(-\rho\). In particular the change of testing norm alone removes the growing pair on the same 24 trial functions. This leaves the full operator unresolved and gives no basis-independent evidence of instability for the forced trial. [Reproduce the gradient-norm calculation](gradient_wave_probe.py)

## A residual check for a candidate vector

For a smooth fast-decaying approximate eigenfunction \(v\), any pressure trial \(p\) with \(\nabla p\in L^2\), and \(\Re\lambda>-\rho\), set

\[
R=(\lambda-L_0)v+F_W(v)+\nabla p .
\]

Integrating the derivative of \(e^{-\lambda t}S(t)v\) and using \(\mathbb P\nabla p=0\) gives \((I-K(\lambda))v=\int_0^\infty e^{-\lambda t}S(t)\mathbb P R\,dt\). On \(L^2\), the gradient heat multiplier at diffusion time \(\nu\tau(t)\) has norm \((2e\nu\tau(t))^{-1/2}\). Therefore

\[
\|(I-K(\lambda))v\|_H
\le \frac{\sqrt{g/(e\nu)}}{2g}\,
\mathrm B\!\left(\frac{\rho+\Re\lambda}{2g},\frac12\right)\|R\|_2 ,
\]

by substituting \(e^{-2gt}\) in the time integral. This bound can assess eigenvector candidates against the full linearized equation using integrated residuals and an explicit pressure approximation. Any eigenvalue certificate still needs a bound on the operator on the complement of those vectors.

When \(R\in\dot H^1\), the projected gradient residual is independent of pressure and can be evaluated directly:

\[
\|(\lambda-L)v\|_{\dot H^1}=\|\nabla\mathbb P R\|_2=\|\operatorname{curl}R\|_2 .
\]

The second equality follows in Fourier variables from \(|\xi|^2|\mathbb P(\xi)\hat R|^2=|\xi\times\hat R|^2\). The same semigroup identity then gives \(\|(I-K(\lambda))v\|_H\le\|\operatorname{curl}R\|_2/(\rho+\Re\lambda)\). The curl identity removes the need to fit a pressure when computing the projected differential residual.

Take the right eigenvector selected by the 24-dimensional \(L^2\) matrix at \(\lambda_0=0.0344566416+0.7895689595i\), with all coefficients rounded to rationals after common rescaling. Exact curl and beta integration enclose \(\|(\lambda_0-L)v\|_H/\|v\|_H\) in \((6.121,6.122)\). This particular vector has relative residual above \(6.119\) throughout the radius-\(0.0013\) disk around \(\lambda_0\), by the reverse triangle inequality for variation in \(\lambda\). Thus the finite growing pair comes with a vector whose error under the full projected differential operator is much larger than its growth rate. The existence of an eigenfunction of the full operator at an eigenvalue in that disk remains open. [Reproduce the rational residual bound](wave_eigenvector_residual.py)

## Decay in the high azimuthal sectors

Write \(S_W=(\nabla W+(\nabla W)^T)/2\) for the strain of a smooth divergence-free axisymmetric base. Define \(s_W=-\lambda_{\min}(S_W)\ge0\). For a velocity in the complex \(m\)-sector with \(n=|m|\ge2\), the Cartesian vector components in a complex orthonormal rotation basis have angular frequencies in \([m-1,m+1]\). The Cartesian gradient tensor transforms by conjugation under the same rotation and has frequencies in \([m-2,m+2]\) in its orthonormal rotation basis. At each \(r>0\),

\[
(n-1)|v|\le|\partial_\phi v|\le r|\nabla v|,\qquad
(n-2)|\nabla v|\le|\partial_\phi\nabla v|\le r|\nabla^2v|.
\]

The middle terms here differentiate Cartesian components, including the rotations of cylindrical basis vectors. Integrating the second inequality bounds \(\|\nabla^2v\|_2^2=\|\Delta v\|_2^2\) from below by \((n-2)^2\|r^{-1}\nabla v\|_2^2\).

In the gradient energy identity pressure has zero pairing, and \(W\cdot\nabla(\nabla v)\) gives zero real contribution because \(W\) is solenoidal. The two terms linear in \(\nabla W\) and quadratic in \(\nabla v\) contract the strain with the row and column Gram matrices of \(\nabla v\). Their combined signed contribution is at most \(2s_W|\nabla v|^2\). The term with \(\nabla^2W\) is bounded by \(|\nabla^2W|_F|v||\nabla v|\). Together with the angular inequalities this gives

\[
\frac12\frac{d}{dt}\|v\|_H^2
\le-\rho\|v\|_H^2+
\int\left(2s_W+\frac{r|\nabla^2 W|_F}{n-1}
-\frac{\nu(n-2)^2}{r^2}\right)|\nabla v|^2\,dy .
\]

For the smooth decaying bases considered here, this identity with the upper bounds extends to mild solutions in \(H\). On each bounded time interval the dilation change of variables \(v(t,y)=e^{-(1-g)t}w(t,e^{-gt}y)\) leaves a heat equation for \(w\) with diffusion coefficient \(\nu e^{-2gt}\) and a transformed projected source in \(L^2_{t,y}\). The source bound uses \(W\in L^\infty\), \(\nabla W\in L^3\), and \(w\in C_t\dot H^1\). Fourier transformation of the Duhamel integral gives \(\Delta w\in L^2_{t,y}\) by the \(L^1\)-in-time kernel bound for each frequency \(\xi\), applied to \(|\xi|^2 e^{-c|\xi|^2(t-s)}\) where \(c\) is the minimum diffusion coefficient on the interval. The initial heat evolution has the same time-integrated bound with initial \(\dot H^1\) norm. The equation gives \(w_t\in L^2_{t,y}\), so the gradient energy identity follows by frequency truncation and passage to the limit. Changing back multiplies the squared gradient norm by \(e^{-2\rho t}\). The transport integration by parts uses bounded \(W\) and \(\nabla v\in L^2\), and the other products are integrable using bounded \(\nabla W\) and \(\nabla^2W\in L^3\).

For the explicit base, scale \(x=y/\Lambda\) and set \(t_0(x)=(1+|x|^2)^{-1}\), \(R=r_x^2/(1+|x|^2)\), \(Z=x_3^2/(1+|x|^2)\). Here \(t_0\) is a spatial coordinate and \(t_0+R+Z=1\). Write \(\epsilon=-1/251\) and let \(P,Q\) be the rational polynomials obtained from the dimensionless field \(B\) by

\[
\tfrac23|S_B|_F^2=t_0^{2+2\epsilon}P,\qquad
|\nabla^2 B|_F^2=t_0^{3+2\epsilon}Q .
\]

These identities follow by differentiating the Cartesian components and evaluating at azimuth angle zero, where every entry has fixed coordinate parity. The strain is trace free, so \(s_W\le\sqrt{2/3}|S_W|_F\). On \(t_0\le2^{-20}\), separate bounds on \(\sqrt P\) and \(\sqrt{RQ}\) give \(2s_W+r|\nabla^2W|_F/(n-1)<\rho/2\), using \(t_0^{1+\epsilon}\le2^{-19}\). On \(t_0\ge2^{-20}\), use \(t_0^\epsilon\le17/16\) and

\[
\left(2\sqrt{R^2P}+\frac{\sqrt{R^3Q}}{n-1}\right)^2
\le 4(1+\eta)R^2P+\frac{1+\eta^{-1}}{(n-1)^2}R^3Q,\qquad \eta=\tfrac1{12}.
\]

The script compares the latter polynomial, multiplied by \((17At_0/16)^2\), with \(\bigl((\rho/2)\Lambda^2 R+\nu(n-2)^2t_0\bigr)^2\). Subtraction and exact Bernstein coefficients on the simplex prove the required pointwise inequality at \(n=37\), hence at all larger \(n\). In these sectors the full linearized mild solution satisfies \(\|v(t)\|_H\le e^{-0.1235t}\|v(0)\|_H\). This excludes unstable eigenvalues in those sectors for this forced base, with the lower sectors still open. [Reproduce the rational angular-sector bound](angular_sector_bound.py)
