# Finite-amplitude counter-rotating trials at the unforced parameter

Appendix C.3 of Alpöge–Buckmaster starts its continuation by adding finite-amplitude rotating waves to a forced axisymmetric state. Its later steps produce a pair of counter-rotating patterns. This motivates testing finite-amplitude quadratic feedback even when the initial axisymmetric field has no verified growing infinitesimal mode. The published computation uses wave numbers from 14 to 20 during continuation and ends at 19 with period near \(0.36\). Its starting coefficients and the later approximate profile remain unavailable in the public tree. [Alpöge–Buckmaster, Appendix C.1–C.3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

### Numerical information visible in the published plots

The three Figure 2 panels and their color bars are separate embedded raster images. Mapping each interior RGB sample to the nearest color on its bar gives rough values for the mean azimuthal velocity, the mean azimuthal vorticity where streamfunction contours do not obscure the pixel, and the modulus of the \(m=19\) velocity coefficient. This is a visual-data diagnostic with quantization and coordinate uncertainty. The plots provide one phase of the field.

The digitized mean swirl is about \(190\) at \((r,z)=(20,20)\), whereas the best order-seven trial with all four balances gives approximately \(1.67\) there in the same physical similarity units. Its largest sampled positive-half-plane mean swirl has magnitude \(25.63\) near \((3.5,3)\). Near \((44,7)\) the plotted first harmonic reaches a modulus near \(57\). In Figure 3, sampling the plotted vertical vorticity on circles at height \(6.5\) and taking ordinary complex angular coefficients puts the peaks of orders \(19,38,57\) near radii \(46,47,46\), with magnitudes about \(9.7,9.6,5.1\), respectively. The mean swirl in the independent trial and the published plot differ substantially in amplitude and location. The higher-harmonic comparison also points to a regime where a single fundamental wave is an incomplete approximation to the published core. [Figures 2 and 3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

A separate rational seed uses degree-12 Bernstein polynomials in \(r^2/(1+r^2+z^2)\), \(z^2/(1+r^2+z^2)\) and \((1+r^2+z^2)^{-1}\) for the mean, in coordinates scaled by length \(40\). Its vorticity is fit through the curl of an axisymmetric vector potential, and the mean swirl is fit directly. Three wave harmonics use curls of axial potentials with radial chirp at frequency \(17.45\). The upper potentials contain a squared factor vanishing on the opposite slice. The conjugate and half-turn copies then preserve the symmetries exactly while fitting one complex angular component of the horizontal vorticity data at a time. The time direction of each upper wave is a choice of the seed. One image at \(s=0\) does not determine that choice. [Plot reader and fit](published_profile_plot_probe.py)

Control of the extrapolation changes this fit materially. With no velocity penalty on the exterior wave samples, the length-40 fit has a sampled weighted envelope of about \(3\times10^7\) at radius \(500\). Penalizing mean and wave velocities independently on exterior radii gives corresponding sampled envelope \(590\), with envelope values in the thousands on the observed core radii. The controlled fit's held-out root-mean-square errors on the visible panels are \(9.40\) for mean swirl and \(3.09\) for the mean azimuthal vorticity. The errors for the three complex vertical vorticity coefficients are \(2.29,2.15,0.92\). The estimates are finite samples, including the exterior check. [Plot reader and fit](published_profile_plot_probe.py)

The plot fit alone gives a projected momentum score of about \(516{,}000\) on a \(30\)-by-\(12\) sample, with full gradient norm about \(14{,}250\). The mean contributes about \(452{,}000\) to the momentum norm. A separate fit to the fundamental modulus uses double curls with zero vertical vorticity and axial curls vanishing on the observed slice. Its first damped step preserves the fitted slice exactly and raises held-out log error from \(1.35769\) to \(1.35836\), so the selected seed omits that step. [Solenoidal seed](published-plot-counterrotating-seed.json)

The coarse grid originally suggested squared length \(-12.66\) by cancellation against the sampled similarity term at squared length \(1600\). The same grid computes the similarity pairing with a relative error of \(0.1300\) against the exact identity \(\langle -\Delta V,D_sV\rangle=\|\nabla V\|_2^2/4\) after phase averaging. Replacing this term by its exact identity and sampling the diffusion and convection separately gives the following results at dimensionless amplitude \(40\).

| Grid | Sampled similarity pairing divided by exact formula | Squared length from enstrophy |
|---|---:|---:|
| \(30\times12\) | 1.130013 | 195.36 |
| \(36\times16\) | 0.876141 | 997.11 |
| \(52\times24\) | 0.999580 | 756.28 |
| \(64\times30\) | 1.000000 | 672.67 |
| \(80\times48\) | 1.000000 | 634.431707 |
| \(96\times64\) | 1.000000 | 634.431707 |

On the two finest grids the squared length estimates differ by less than \(4\times10^{-7}\). Using that length with the original dimensionless velocity changes the core's physical scale from \(40\) to about \(25.19\) and rescales the amplitudes in the digitized figures. A damped change of only the steady swirl lowered the \(28\)-by-\(12\) fixed-scale momentum score from about \(517{,}000\) to \(306{,}000\). It changed the inferred squared length at amplitude \(40\) to about \(-651\) on the \(52\)-by-\(24\) grid. The fit with the smaller fixed-scale momentum score therefore has the wrong sign in the finer sampled enstrophy test, and the baseline fit still has a large sampled momentum defect. Reproduce the scalar check with `python3 -B length_scale_fit.py published-plot-counterrotating-seed.json --frequency 17.45 --amplitude 40 --sample-enstrophy --gauss --radial-points 96 --angular-points 64`. [Scale diagnostic](length_scale_fit.py)

A second correction jointly changes the steady swirl and the meridional velocity, using localized vector potentials so that the correction is exactly solenoidal. On the \(48\)-by-\(24\) fitting grid its linearized change of enstrophy-balancing squared length is zero, and the full step moves the sampled length from \(756.28\) to \(390.59\). The sampled momentum decreases from \(933{,}297\) to \(606{,}346\) there. On a \(78\)-by-\(48\) sample the balanced baseline gives squared length \(634.43\) and momentum \(1{,}051{,}047\) at amplitude \(40\). The full correction gives squared length \(27.10\) and momentum \(4{,}466{,}945\) at the same amplitude. The full step is therefore rejected at the refined resolution.

For both checkpoints, the Laurent monomial supports give angular polynomial degree bounds \(122,124,150\) for the squared gradient, squared Laplacian, and nonlinear enstrophy density. The common radial phase cancels in these phase-averaged products. In the variable \(\mu=y_3/|y|\), even cylindrical radial powers become polynomials in \(1-\mu^2\), and odd axial powers integrate to zero by symmetry. Thus \(76\) Gauss–Legendre nodes suffice for the angular part of all these integrals in exact arithmetic. This degree check addresses angular aliasing. The radial integration and floating-point evaluation still require separate verification.

At \(82\)-by-\(76\) nodes, a line search using the same exactly solenoidal correction selects a half step at squared length \(440.6444141\). The sampled full momentum after the finite pressure fit is about \(883{,}906\), compared with \(1{,}051{,}047\) at zero step. At steps \(3/8\), \(5/8\), and one the scores are \(891{,}743\), \(918{,}405\), and \(4{,}466{,}948\), respectively. These comparisons use the physical scaling at every step and the global enstrophy equation to choose its own length.

The baseline's steady contribution is sensitive to the pressure treatment. A spherical Leray calculation on a \(220\)-point log-radial grid, with \(80\) angular nodes and degrees through 104, gives sampled raw, projected, and purely swirling norms of \(1{,}078{,}932\), \(280{,}083\), and \(211{,}369\). The previous finite pressure span gives \(908{,}406\) for the projected steady contribution. These are sampled comparisons and the smaller value has no certified quadrature error bound. The substantial difference motivates checking the projected wave contributions before choosing a further correction. Reproduce the steady calculation with `python3 -B axisymmetric_pressure_probe.py published-plot-counterrotating-seed.json --frequency 17.45 --amplitude 40 --length-squared 634.431707`. [Spherical mean projection](axisymmetric_pressure_probe.py)

For a nonzero azimuthal sector, normalized associated Legendre functions give the radial, angular gradient, and toroidal coefficients of the residual. The radial Green formula applies to the poloidal coefficients. Each log-radial cell integrates the product of the exponential kernel, a linear interpolation of the radial phase, and a linear interpolation of the coefficient with that phase removed. A manufactured gradient with degree seven and phase \(-17.45\log(1+r^2)\) leaves relative projected remainders \(0.0135791\), \(0.0024928\), and \(0.0005866\) on grids of 101, 201, and 401 radial points. The zero-phase recurrence agrees with the axisymmetric implementation up to \(1.6\times10^{-14}\) in the tested relative norm. The script reports one conjugate group. For the reflected wave pair of this particular checkpoint there are two groups of the same norm. [Spherical harmonic projection](spherical_pressure_probe.py)

At the two sampled enstrophy lengths, the spherical steady and fundamental norms both decrease under the half step. The two wave groups are combined by orthogonality. The exact half-step checkpoint has the same wave coefficients, conjugacy, rotation symmetry, and divergence condition as the baseline.

| Shape and squared length | Steady Leray residual | Fundamental pair Leray residual |
|---|---:|---:|
| Baseline, \(634.431707\) | \(280{,}083\) | \(351{,}268\) |
| Half step, \(440.6444141\) | \(232{,}166\) | \(309{,}779\) |

The fundamental comparison uses \(180\) radial nodes, \(76\) angular nodes, and degrees through \(75\). The squared poloidal norm of a manufactured chirped field with an added gradient converges to its known value with relative errors \(0.015299\), \(0.003743\), and \(0.000929\) on 100, 200, and 400 radial points. Its toroidal norm agrees to rounding precision. The trial residuals still need validated quadrature bounds and display no small-defect regime. Reproduce the fundamental half-step score with `python3 -B spherical_pressure_probe.py published-plot-enstrophy-half-step.json --frequency 17.45 --amplitude 40 --length-squared 440.64441410015706 --sector 19 1`. [Half-step rational checkpoint](published-plot-enstrophy-half-step.json)

The steady azimuthal coefficient has zero pressure gradient, since it is azimuthally invariant. At the stated rational lengths its physical norm is rigorously enclosed in \([211368.706203,211368.706208]\) for the baseline and \([181346.597422,181346.597427]\) for the half step by rational beta integration. This component alone supplies a corresponding lower bound for each full momentum residual at those lengths. The exact balance length and the poloidal projection require separate enclosures. Reproduce the rational azimuthal test by adding `--exact-swirl` to the mean probe at the appropriate checkpoint and length. [Rational azimuthal projection](axisymmetric_pressure_probe.py)

The local pressure-source rotation test can also be evaluated on this independent half-step checkpoint. For a solenoidal field use \(\mathcal T=\operatorname{tr}[(\nabla U)^2]\), including the cylindrical connection terms in \(\nabla U\). For each pair \((r,z)\) write \(w_{m,n}=|\mathcal T_{m,n}|^2\), and let \(A=\sum m^2w_{m,n}\), \(B=\sum mnw_{m,n}\), \(C=\sum n^2w_{m,n}\). The least defect of the phase-and-angle derivative with coefficient \(n+a m\), relative to the unrotated time derivative, is \(\sqrt{1-B^2/(AC)}\), attained at \(a=-B/A\). This compares the full circle and phase cycle at one meridional point. Stereographic rational points make all radial power factors rational, and the shared logarithmic phase drops out after grouping the product modes. The coefficient sums and their squares were evaluated exactly, with rounding only for display.

| Meridional point in length-40 coordinates | Best \(a\) | Relative pressure-source defect |
|---|---:|---:|
| \((38.2732,5.9802)\) | \(0.0526196\) | \(0.0217045\) |
| \((38.3655,7.3780)\) | \(0.0525939\) | \(0.0387741\) |
| \((40,20)\) | \(0.0283426\) | \(0.849974\) |
| \((38.0952,0)\) | \(0\) | \(1\) |
| \((38.2732,-5.9802)\) | \(-0.0526196\) | \(0.0217045\) |
| \((22.2841,17.8273)\) | \(0.0497557\) | \(0.326456\) |

In this trial, a nearly rigid upper wave around the published horizontal slice gives way to substantial pressure-source variation elsewhere. At the indicated equatorial radius the half-turn cancels \(B\) exactly, while the axisymmetric fourth temporal harmonic is nonzero. These values describe the independent trial derived from the figures. [Exact point diagnostic](local_pressure_rotation.py) · [Local obstruction for exact profiles](ProfileTail.md#local-pressure-source-variation-in-a-counterrotating-profile)

## An explicit wave pair with the profile symmetries

Use cylindrical coordinates \((r,\phi,z)\) in \(x=y/\Lambda\), \(q=r^2+z^2\), \(t_0=(1+q)^{-1}\), \(m=19\), \(\omega=35/2\), and \(\theta=\omega(s-\log(1+q))\). Here \(s\) is similarity time and the period is \(2\pi/\omega\). For a real amplitude-asymmetry parameter \(c\), put \(f_\pm=t_0^b(1\pm c z\sqrt{t_0})\). Generate the unit positive wave by taking the curl of the vertical vector potential with scalar part \(\operatorname{Re}[r^m f_+ e^{i(m\phi+\theta)}]\). Obtain the other wave by transforming that velocity by \(R_*:(x_1,x_2,x_3)\mapsto(x_1,-x_2,-x_3)\). The sum \(V\) is solenoidal, has zero vertical velocity, and is invariant under \(R_*\) and axial rotation by \(2\pi/19\). A half-period shift equals rotation by \(\pi/19\). The radial phase has the sign required to become a physical-space logarithmic phase in the far field.

Writing \(D=m+2r^2\partial_q\) and \(P=2\omega r^2t_0\), the complex radial and azimuthal amplitudes of the positive wave after factoring out \(r^{m-1}\) are \(im f_+\) and \(-D f_++iP f_+\). Those of the reflected wave are \(im f_-\) and \(D f_--iP f_-\). The respective phase factors are \(e^{i(m\phi+\theta)}\) and \(e^{i(-m\phi+\theta)}\).

## The mean and second-harmonic toroidal stresses

Let brackets denote azimuthal averaging. The stress \(\langle V_r V_\phi\rangle\) has only temporal harmonics \(0,\pm2\). Its steady coefficient and its coefficient of \(e^{2i\theta}\) are

\[
4m\omega c\,r^{2m}z\,t_0^{2b+3/2},
\qquad
\frac{imc}{2}\,r^{2m}z\,t_0^{2b+3/2}.
\]

For the steady coefficient, the product with each complex conjugate is halved by taking real parts. The reflected term reverses the stress sign and replaces \(f_+\) by \(f_-\), leaving the difference of their squares. For the second harmonic, the cross product has coefficient \(im(f_+D f_--f_-D f_+)/4\) before restoring \(r^{2m-2}\). The two \(P\) terms cancel and the difference is \(2c r^2 z t_0^{2b+3/2}\).

The azimuthally averaged toroidal convection is \(r^{-2}\partial_r(r^2\langle V_rV_\phi\rangle)\). Let \(d=2b+3/2\) and \(J=2m+2-2d r^2t_0\). The corresponding coefficients, with the common \(c r^{2m-1}z t_0^d\) removed, are

\[
4m\omega J,\qquad \frac{im}{2}\bigl(J-4i\omega r^2 t_0\bigr).
\]

The real part of the second coefficient is \(2m\omega r^2t_0\), which is positive away from the axis. Therefore every nonzero asymmetric pair of this form has a nonzero second-harmonic toroidal residual when added to a steady axisymmetric field. The linear similarity terms preserve azimuthal frequency, each cross term with the mean has wave number \(m\) or \(-m\), and the azimuthal average of the pressure gradient in the toroidal direction vanishes. An exact profile built from these two waves and an azimuthal mean must account for a time-dependent response or additional wave interactions.

## Measuring the residual at \(g=1/2\)

Take the joint fitted axisymmetric field as the mean, preserving its coefficients and changing its exponents to give the degree \(-1\) tail at \(g=1/2\). With \(\nu=1\), \(A=459\) and \(\Lambda^2=53\), form \(U=(A/\Lambda)(B+aV)\). Write \(R_\phi\) for the steady dimensionless toroidal residual of \(B\), with physical residual scaled by \(A/\Lambda^3\). Write \(C_0,C_2\) for the wave coefficients above with \(c=1\), including their radial and vertical factors. Then the squared period-averaged \(L^2\) norm of the axisymmetric toroidal residual, in the same scaling, is

\[
\|R_\phi\|_2^2+2x\langle R_\phi,C_0\rangle
  +x^2\bigl(\|C_0\|_2^2+2\|C_2\|_2^2\bigr),
\qquad x=Aa^2c .
\]

Parseval gives the factor two on the second harmonic. The script integrates the coefficients using beta recurrences with rational enclosures and minimizes the scalar quadratic. For all six powers \(b=10,\ldots,15\) and every real \(x\), more than \(95\%\) of the original axisymmetric toroidal residual norm remains. The best of the six is \(b=10\), with one rational choice of amplitude squared and sign giving remaining fraction in \((0.9529,0.9531)\). The physical wave has time-averaged squared gradient norm with square root between \(6000\) and \(6600\). The full residual includes other azimuthal sectors and the poloidal part, while the measured toroidal part alone already excludes an exact solution in this family. The first corrective axisymmetric harmonic indicated by the calculation is the pulsating swirl at \(2\omega\). [Reproduce the rational calculation](counterrotating_mean_probe.py)

## Fitting the axisymmetric pulsation

Keep the \(b=10\) wave pair at the amplitude found above, the steady swirl, and the poloidal mean \(B_r=rp,\ B_z=zu\). Add \(2\operatorname{Re}(r^k zF e^{2i\theta})e_\phi\) inside the dimensionless velocity, with \(k=37\). The \(n=2\) azimuthal-mean toroidal equation is linear in the complex envelope \(F\). The product with the axisymmetric poloidal flow contributes, while the cross terms with the two nonaxisymmetric waves integrate to zero in angle. The angular mean of the pressure derivative also vanishes.

Set \(\Omega=2\omega\), \(\mathcal D_q=\partial_q-i\Omega t_0\), and \(\mathcal D_z=\partial_z|_q+2z\mathcal D_q\). Upon factoring out \(r^{k-2}z e^{2i\theta}\), the dimensionless residual contributed by the correction is

\[
\begin{aligned}
&(1-k^2)F+r^2\Bigg\{
\Lambda^2\Big[\big(\tfrac{k+2}{2}+i\Omega\big)F
                 +q\mathcal D_qF+\tfrac12 z\partial_z|_qF\Big]\\
&\quad-\Big[4(k+1)\mathcal D_qF+4r^2\mathcal D_q^2F+
             \mathcal D_z^2F+2z^{-1}\mathcal D_zF\Big]\\
&\quad+A\Big[p\big((k+1)F+2r^2\mathcal D_qF\big)+u(F+z\mathcal D_zF)\Big]\Bigg\}.
\end{aligned}
\]

The term \(1-k^2\) comes from the cylindrical vector Laplacian. The phase derivatives include the derivatives of \(-\Omega\log(1+q)\). The selected envelopes are even in \(z\), so \(\mathcal D_z F\) is odd and the division by \(z\) is regular. The zero-frequency case with \(k=1\) agrees term by term with the separate steady toroidal formula.

Fit the residual against the twelve complex envelopes \(z^{2j}t_0^{43/2+j+l}\), with \(0\le j\le2\) and \(0\le l\le3\). The least-squares solve selects coefficients, which are rounded to rationals. A direct rational enclosure of the corrected \(n=2\) residual norm gives a fraction in \((0.11070,0.11071)\) of the original second-harmonic norm. The combined azimuthal-mean toroidal residual has remaining fraction in \((0.9507,0.9510)\) relative to the seed without waves or pulsation. Its dominant steady term is independent of this correction.

## A pressure-independent fourth harmonic

With the poloidal mean frozen, the new swirl creates a fourth temporal harmonic in radial convection through the centrifugal term. Its azimuthal-mean complex Fourier coefficient in dimensionless residual units is

\[
G_4=-A r^{2k-1}z^2 F^2 e^{-4i\omega\log(1+q)}e_r .
\]

The pair of waves contributes only frequencies \(0,\pm2\) after angle averaging. The steady poloidal mean has zero fourth harmonic, and a cross term between the pulsation and one of the waves is nonaxisymmetric. Thus the displayed field accounts for the entire azimuthal-mean fourth harmonic before pressure. Its curl has azimuthal component \(\partial_z(G_4)_r\). A nonzero decaying \(G_4\) of this form has nonzero curl, since a radial coefficient constant in \(z\) must vanish by decay. In particular the fourth harmonic in this family cannot be removed by a pressure choice.

Testing with \(\operatorname{curl}\operatorname{curl}G_4\) gives

\[
\frac{\|\operatorname{curl}G_4\|_2^4}{\|\operatorname{curl}\operatorname{curl}G_4\|_2^2}
\le\|\mathbb P G_4\|_2^2\le\|G_4\|_2^2 .
\]

This follows by integration by parts and Cauchy–Schwarz because the test is solenoidal. Rational integration encloses this projected squared norm divided by \(\pi^2\) between \(1.328\times10^{-11}\) and \(3.629\times10^{-10}\) for the twelve-term fit. These are bounds on one complex Fourier coefficient. Recovering the physical force multiplies norms by \(A/\Lambda^{3/2}\). This is a small residual compared with the unresolved steady axisymmetric component. The full nonaxisymmetric and poloidal residuals have yet to be fitted. [Reproduce the pulsation fit and pressure-independent bound](pulsating_swirl_probe.py)

## Bounding the full residual over one period

For the same wave, mean and pulsating swirl, use all Fourier pairs \((m',n)\) in the angle and time. The wave amplitude is the positive square root of the previous fitted amplitude squared, rounded to twelve decimal places. The pulsating swirl is then refitted with this rational amplitude. The divergence of each Fourier coefficient of the resulting trial vanishes identically.

Write \(V\) for the resulting complete dimensionless velocity in this section. In the normalization \(U(s,y)=(A/\Lambda)V(s,y/\Lambda)\), a dimensionless pressure-independent representative of the momentum residual is

\[
R=\Lambda^2\bigl(\partial_s V+\tfrac12 V+\tfrac12 x\cdot\nabla V\bigr)
            +\operatorname{curl}\operatorname{curl}V
            +A(\operatorname{curl}V)\times V .
\]

Its difference from the usual convective form is a gradient, by the vorticity identity and solenoidality. The symbolic calculation retains each monomial \(r^k z^j t_0^b e^{i(m'\phi+n\theta)}\). For its similarity derivative the time and radial derivatives combine to give

\[
\bigl(\partial_s+\tfrac12+\tfrac12 x\cdot\nabla\bigr)
  [r^k z^j t_0^b e^{i(m'\phi+n\theta)}]
=\left[\tfrac{1+k+j}{2}-b+(b+in\omega)t_0\right]
   r^kz^jt_0^b e^{i(m'\phi+n\theta)} .
\]

This combines the terms with a degree \(-1\) tail before integration. The curls retain all cylindrical frame terms, and the quadratic term forms all pairwise products of input Fourier coefficients. Testing each output \(R_{m',n}\) against its double curl gives a lower bound on \(\|\mathbb P R_{m',n}\|_2^2\) as in the fourth-harmonic estimate above. The raw norm gives an upper bound. Each inner product uses exact beta recurrences with rational enclosures. The azimuthal wave numbers and temporal harmonics are orthogonal for the period-averaged square, including the two different counter-rotating fundamental waves. Parseval then sums the bounds with their conjugate multiplicities.

After conversion to physical units, the **full period-averaged squared residual has square root between \(57{,}600\) and \(107{,}400\)** after minimization over pressure gradients. The two fundamental modes \((m',n)=(19,1),(-19,1)\) each contribute more than \(40{,}500\) in norm when grouped with their real-field conjugates. The steady azimuthal mean contributes less than \(9{,}800\) even before pressure is fitted. This identifies the fundamental waveform as the largest discrepancy for the tested profile. The small second-harmonic swirl correction closes very little of the full residual.

The generic residual calculation also recovers the earlier second-harmonic toroidal norm. Its fourth-harmonic curl agrees exactly with the curl of the separately derived centrifugal term, including the radial phase. [Reproduce the full residual bounds](full_profile_residual.py)

### Scaling the same wave envelopes

Hold the steady mean and all envelopes fixed. Multiply each fundamental wave by \(h\ge0\) and the fitted pulsating swirl by \(h^2\). Since the equation is quadratic, the steady mean residual is \(M_0+h^2 M_2+h^4 M_4\). The residual in the four fundamental Fourier pairs is \(hL_1+h^3L_3\), where \(L_3\) comes from interaction with the pulsation. All other modes have zero residual at \(h=0\). Here \(M_j,L_j\) denote physical force fields in their indicated Fourier groups.

Let \(U_j\) be upper bounds on \(\|M_j\|\), \(G_1\) a lower bound on \(\|\mathbb P L_1\|\), and \(G_3\) an upper bound on \(\|L_3\|\), in the same period-averaged norm. For \(G_1>h^2G_3\), the difference between the squared full projected residual at multiplier \(h\) and the squared residual of the steady mean has lower bound

\[
h^2\big[(G_1-h^2G_3)^2-2U_0(U_2+h^2U_4)\big].
\]

The fundamental group gives the first term by the reverse triangle inequality. Expanding the square of the steady mean group bounds its possible decrease by the second term. The other Fourier groups add nonnegative contributions. The verified bounds \(G_1=57{,}000,\ G_3=300,\ U_0=11{,}000,\ U_2=75{,}000,\ U_4=1\) give a difference greater than \(1.4\times10^9h^2\) for \(0<h\le2\).

The steady \((m',n)=(38,0)\) coefficient and its conjugate arise entirely from two fundamental waves and scale exactly as \(h^2\). Their combined projected norm is greater than \(4600\) at \(h=1\). For \(h\ge2\) this group alone has norm above \(18{,}400\), exceeding the \(11{,}000\) upper bound for the steady mean at \(h=0\). Consequently every positive amplitude along this path gives a strictly larger full residual than the steady trial. The conclusion applies to the fixed wave shapes and their scaled pulsation. [Reproduce the amplitude-path bounds](full_profile_residual.py)

## Varying the fundamental wave shapes

Hold the steady mean \(B\), the fitted axisymmetric pulsation \(P_2\), and the period fixed. Let \(w\) be the complex velocity coefficient at \((m,n)=(19,1)\). Its coefficient \(w^\flat\) at \((19,-1)\) is obtained by reflection across the vertical coordinate and conjugation, with the cylindrical basis transformed by the rotation \(R_*\). The \((19,1)\) residual is real-linear in \(w\). In addition to its drift and diffusion, it contains the four products

\[
A\big[(\operatorname{curl}B)\times w+(\operatorname{curl}w)\times B
 +(\operatorname{curl}P_2)\times w^\flat
 +(\operatorname{curl}w^\flat)\times P_2\big]
\]

in the dimensionless normalization above. Products of two fundamental inputs have angular wave numbers \(0\) or \(\pm38\) and make no contribution here. The code checks this operator against the earlier full convolution on the original wave.

Build the new solenoidal waves as curls of potentials \(r^{19}f e_z\) and \(r^{20}f e_\phi\) times the same Fourier phase. The second potential permits vertical velocity. Each basis uses the even and odd envelopes \(t_0^b\) and \(z t_0^{b+1/2}\), with both real and imaginary coefficients. In one fit both velocity types decay at least as \(|x|^{-2}\). In the other, the smallest power in each potential permits the degree \(-1\) far field. Each fit selects a vector by minimizing the square of the curl of the fundamental residual divided by \(\|\operatorname{curl}w\|_2^2\) on a meridional quadrature grid. This quantity is independent of pressure. The selected vector is rescaled to the original wave's approximate gradient norm, then rounded to rational coefficients. Gradient norm, curl of the residual, projected force bounds and steady toroidal response are integrated separately on the resulting rational fields. [Reproduce the wave-shape fits](fundamental_wave_fit.py)

| Wave fit | Change in wave gradient norm | Curl residual as a fraction of the original | Projected fundamental residual norm | Steady toroidal residual relative to the steady field without waves |
|---|---:|---:|---:|---:|
| Decay at least \(\lvert x\rvert^{-2}\) | less than \(0.1\%\) | \(37.32\%\)–\(37.34\%\) | \(26{,}200\)–\(49{,}200\) | \(104.3\%\)–\(104.5\%\) |
| Degree \(-1\) tail allowed | increase of \(0.3\%\)–\(0.4\%\) | \(10.40\%\)–\(10.42\%\) | \(8{,}200\)–\(21{,}900\) | \(99.32\%\)–\(99.35\%\) |

The original lower bound for the fundamental group was above \(57{,}200\). Allowing the slower tail in the trial span reduces the measured fundamental residual substantially, with a small improvement in the steady toroidal equation. The fit uses a quadrature eigenvector to select a candidate, and the intervals enclose the selected rational fields.

Summing the raw residual over every generated Fourier pair bounds the complete projected residual from above. This gives upper bounds of \(65{,}700\) for the faster-decaying fit and \(28{,}300\) for the fit with a degree \(-1\) tail. The latter, together with its fundamental lower bound, puts its full pressure-minimized residual between \(8{,}200\) and \(28{,}300\). The original full residual was above \(57{,}600\), so the new upper bound is less than half the old lower bound. For an exact profile the leading trace-subtracted velocity must decay like \(O(|x|^{-3})\). The horizontal basis used here also permits degree \(-2\) terms, so the fit does not enforce that asymptotic condition. [Tail condition](ProfileTail.md#derivation-of-the-error-bound)

For comparing shapes, the direction of the initial toroidal response itself has a quadratic formula. Let \(b_\phi e_\phi\) be the steady toroidal residual before adding waves. For a real pair \(V\), let \(\overline{\phantom{T}}\) denote time and azimuthal averaging. If the quadratic response is \(T_\phi e_\phi\), integration by parts gives

\[
\langle b_\phi,T_\phi\rangle =
-\int_{\mathbb R^3}\left[
  \bigl(\partial_r b_\phi-b_\phi/r\bigr)\,\overline{V_rV_\phi}
 +(\partial_z b_\phi)\,\overline{V_zV_\phi}
\right]\,dx .
\]

Here the constant \(A>0\) in the dimensionless nonlinear term has been divided out. The first coefficient includes the curvature term from the cylindrical frame. The integral is a real quadratic form in wave coefficients. A negative value is required for the period-averaged steady toroidal residual to decrease at sufficiently small squared amplitude. This supplies a constraint that can be imposed alongside the fundamental residual when fitting a shape.

Both new waves drive the initial steady toroidal residual down. In units of the original squared toroidal residual, the derivative with respect to squared amplitude multiplier at zero is approximately \(-0.22460\) for the faster-decaying fit and \(-0.04286\) for the slower-tail fit. The larger positive term quadratic in squared amplitude explains why the faster-decaying wave increases the steady residual at the tested amplitude.

## Enforcing the first allowable far-field powers

The next fit uses powers \(b=19/2,21/2,23/2,27/2\) in the vertical potential and \(b=10,11,12,14\) in the azimuthal potential, with the previous even and odd envelopes. The resulting velocity powers are \(-1,-3,-5,\ldots\). The factor \(e^{-in\omega\log(1+|x|^2)}\) differs from \(e^{-2in\omega\log|x|}\) by \(O(|x|^{-2})\) times a unit phase. Consequently this trial has a terminal trace and an \(O(|x|^{-3})\) trace-subtracted remainder, as required of an exact profile.

The refit keeps the gradient norm within \(0.1\%\) of the original wave. The projected fundamental residual lies between \(12{,}100\) and \(24{,}900\), and the full residual is below \(33{,}300\) before optimizing pressure. Thus the enforced far field retains a substantial reduction from the original full lower bound of \(57{,}600\). The steady toroidal residual at the tested amplitude is about \(3.2\%\) higher than for the steady trial without waves.

### The period-averaged energy test

In dimensionless variables, let \(E\) be the period average of the spatial integral of \(|V|^2-|H_V|^2\) and \(D\) the period average of the spatial integral of \(|\nabla V|^2\), both divided by \(\pi^2\). Here \(H_V\) is the leading terminal tail. Physical scaling gives \(A^2\Lambda\pi^2 E\) and \(A^2\pi^2D/\Lambda\), respectively. The necessary energy identity is \(\Lambda^2 E=4D\). [Renormalized energy identity](ProfileTail.md#energy-after-subtracting-the-terminal-tail)

After angle and time averaging, the cross terms of distinct Fourier pairs vanish, and the unit logarithmic phase cancels within each pair. For each squared monomial \(r^kz^j(1+\rho^2)^{-b}\), with \(\rho=|x|\) and even \(k,j\), the radial integral has power \(2p=2+k+j\). When \(b=p\), subtract its leading radial integrand \(1\). Integration by parts gives

\[
\int_0^\infty\left[\rho^{2p}(1+\rho^2)^{-p}-1\right]\,d\rho
=-2p\int_0^\infty \rho^{2p}(1+\rho^2)^{-(p+1)}\,d\rho.
\]

All other surviving monomials have \(b\ge p+1\) and converge directly. This evaluates the energy and dissipation by the same convergent beta integral routines. The code checks the degree of each velocity monomial before this calculation.

| Group | Renormalized energy \(E\) | Dissipation \(D\) | Defect \(53E-4D\) |
|---|---:|---:|---:|
| Steady axisymmetric mean | \(-6.13088\) | \(2.71319\) | \(-335.78953\) |
| Fundamental waves | \(-12.94576\) | \(142.95945\) | \(-1257.96307\) |
| Axisymmetric pulsation | \(1.72425\times10^{-6}\) | \(4.14633\times10^{-4}\) | \(-1.56715\times10^{-3}\) |

The signs hold in rational intervals. Scaling these fixed waves by \(h\) and the pulsation by \(h^2\) multiplies the last two rows by \(h^2\) and \(h^4\), respectively. All coefficients of the resulting energy-defect polynomial are strictly negative, so this entire family fails the necessary identity at \(\Lambda^2=53\). At \(h=1\) the total \(E\) is itself negative, so a change of spatial scale alone cannot restore the balance for those fixed relative amplitudes.

### Adjusting the steady swirl to match the mean energy

Keep the wave and pulsation fixed and add \(cJ\) to the steady mean, where \(J=r z(1+|x|^2)^{-5/2}e_\phi\). The correction is solenoidal and of degree \(-3\), so the terminal trace stays fixed. In the energy defect \(53E-4D\), only the steady component changes and the dependence on \(c\) is quadratic. The constant term is negative and the quadratic coefficient \(53\|J\|_2^2-4\|\operatorname{curl}J\|_2^2\), in the normalized integral, is positive. Opposite signs at the rational endpoints \(56.8403922\) and \(56.8403924\) enclose the unique positive root. At this coefficient the period-averaged energy identity holds exactly.

For the momentum residual, the entire steady group is \(B_0+c B_1+c^2 B_2\), where \(B_2=A(\operatorname{curl}J)\times J\). Its surviving radial convection includes the centrifugal term \(-A J_\phi^2/r\) up to a gradient. The pressure-independent lower bound

\[
\|\mathbb P R(c)\|_{L^2_{s,y}}
\ge c^2\|\mathbb P B_2\|_2-c\|B_1\|_2-\|B_0\|_2
\]

uses the reverse triangle inequality on the steady group. Repeat the double-curl test on \(B_2\), and propagate the two rational endpoints to bound this expression. For the upper bound, expand the full raw residual about the interval midpoint and bound the linear and quadratic changes in the same period-averaged norm. This computes the residual at the exact energy root via an enclosure without treating a rounded coefficient as an exact root. [Reproduce the tail-constrained fit and energy calculation](fundamental_wave_fit.py)

In physical units the normalized coefficient bounds are \(\|\mathbb P B_2\|_2\ge97\), \(\|B_1\|_2\le2219\) and \(\|B_0\|_2\le7343\). The projected full residual at the positive energy root lies between \(179{,}900\) and \(1{,}270{,}200\). Its lower bound is more than five times the upper bound before the energy adjustment. This one-direction adjustment satisfies the averaged energy identity while introducing a large pressure-independent steady residual.

## The equation for the degree \(-3\) tail

Work with the tail-constrained fit before adjusting its steady swirl. Write \(\rho=|x|\) and \(\mu=z/\rho\). For each angular and temporal Fourier pair \((m,n)\), factor out \(e^{im\phi+in\omega s-2in\omega\log\rho}\) in the far field. Let \(H\) be the degree \(-1\) part and \(J\) the degree \(-3\) part with this phase removed from the definition of degree. A profile with a differentiable expansion through this order must satisfy the momentum equation at degree \(-3\). The similarity derivative annihilates \(H\) and acts as \(-1\) on \(J\), including cancellation between time and logarithmic radial phase. The remaining degree \(-3\) terms give

\[
C-\Lambda^2 J,\qquad
C=\operatorname{curl}\operatorname{curl}H + A(\operatorname{curl}H)\times H .
\]

The curl of this expression must vanish. The quadratic source includes the products of leading tails and can require a degree \(-3\) coefficient in modes missing from the original trial.

For each pair, solve \(\Delta P=\operatorname{div}C\) in degree \(-2\) with the same phase. Separate the angular factors of a scalar as \((1-\mu^2)^{|m|/2}p(\mu)\). If \(\lambda=-2-2in\omega\), the Laplacian on the polynomial \(p\) has the action

\[
(1-\mu^2)p''-2(|m|+1)\mu p'
 + \bigl[\lambda(\lambda+1)-|m|(|m|+1)\bigr]p .
\]

The matrix in monomials is triangular. At \(\mu^j\) its diagonal is \(\lambda(\lambda+1)-(|m|+j)(|m|+j+1)\). For nonzero \(n\) the diagonal has nonzero imaginary part. For \(n=0\) the only possible resonance is at spherical degree one. The rotation by \(2\pi/19\) excludes \(m=\pm1\), and the rotation by \(\pi\) around the first axis removes the odd axisymmetric degree-one scalar. The exact triangular solve gives \(J_*=(C-\nabla P)/\Lambda^2\) with zero divergence. For the trial's actual \(J\), one must also expand \((1+\rho^2)^{-b-in\omega}\) through its second term. The degree \(-1\) monomials contribute \(-(b+in\omega)\rho^{-2}\) times their leading terms to \(J\).

For a divergence-free difference \(D=J_*-J\) in one Fourier pair, the homogeneity identity is

\[
\operatorname{curl}(x\times D)=(1+2in\omega)D .
\]

The script turns \(x\times D/(1+2in\omega)\) into a smooth vector potential by writing each Cartesian rotation component with its required cylindrical power. Replace each \(\rho^{-2b-2in\omega}\) by \((1+\rho^2)^{-b-in\omega}\), and multiply the potential by \((\rho^2/(1+\rho^2))^8\). Its curl restores \(J_*\), leaves \(H\) fixed, and has exact zero divergence. Rational angular algebra finds a nonzero degree-\(-4\) curl defect in 13 Fourier pairs of the original trial. The correction cancels those coefficients exactly. [Reproduce the angular test and correction](second_tail_correction.py)

With this cutoff, the renormalized energy becomes \(108.71517\) in the normalization above. The energy defect is still negative, about \(-25{,}777.03\), because the added angular and radial gradients increase dissipation. The trial therefore satisfies the first two far-field equations while failing the global mean energy identity.

A smooth cutoff supported wholly outside \(\rho=R\) can enforce the same second coefficient with arbitrarily small effect on the global residual. Apply it to the homogeneous potential above, using a cutoff equal to one beyond \(2R\). Its derivatives through order three are bounded by constants times \(R^{-k}\) in the transition annulus. The curl correction and its spatial derivatives decay there and outside as \(\rho^{-3-k}\), and a time derivative preserves the spatial decay. The similarity-derivative change is \(O(\rho^{-3})\), the viscous change and mixed convection are \(O(\rho^{-5})\), and the self interaction is \(O(\rho^{-7})\). Their combined \(L^2\) norm is \(O(R^{-3/2})\), uniformly in phase. The change in renormalized energy is \(O(R^{-1})\) and the change in dissipation is \(O(R^{-3})\). In particular a sufficiently distant cutoff enforces both tail orders for this trial while retaining the strict full residual upper bound \(33{,}300\) and its negative mean renormalized energy.

### Matching the averaged energy with a far-field annulus

The same corrected trial can be made to satisfy the averaged energy equation with a smaller residual allowance than the steady-swirl adjustment. Start with a sufficiently distant tail correction so that its full raw residual is below \(33{,}300\) and \(F=4D-\Lambda^2E\) lies in \((0,1594)\). Both bounds follow by continuity from the uncorrected tail-constrained trial and the two cutoff estimates above. Its velocity has temporal frequencies \(|n|\le2\).

Let \(f\in C_c^\infty((0,1))\) be real and nonzero. For \(L>0\), let \(\xi=(\log\rho-\log R)/L\) and form the solenoidal toroidal field

\[
U_{R,L}=\rho^{-3/2}f(\xi)\,\frac{r z}{\rho^2}\,
          \cos\bigl(6\omega(s-2\log \rho)\bigr)\,e_\phi .
\]

This is smooth with compact spatial support, preserves the profile symmetries and leaves both tail coefficients unchanged. Its time frequencies \(\pm6\) give exact orthogonality to the rest of the velocity in the period-averaged energy and dissipation, including after subtraction of the common tail. In the same normalized integrals write \(E_U=\|U_{R,L}\|^2/\pi^2\) and \(D_U=\|\nabla U_{R,L}\|^2/\pi^2\), with the norms averaged over one period. For fixed \(L\), \(E_U>0\) is independent of \(R\) by the logarithmic radial change of variables, and \(D_U=O(R^{-2})\). Adding \(aU_{R,L}\) with \(a^2=F/(\Lambda^2 E_U-4D_U)\) therefore gives the exact averaged energy balance for large \(R\).

In the similarity derivative, the time and radial logarithmic phase terms cancel. The remaining radial factor is \(-f/4+f'/(2L)\) in place of \(f\). Its norm divided by the velocity norm is exactly

\[
 \left(\frac1{16}+\frac{\int_0^1 |f'|^2}{4L^2\int_0^1 |f|^2}\right)^{1/2},
\]

since \(\int f f'=0\). For fixed \(L\), the viscous and mixed convective changes in \(L^2\) are \(O(R^{-2})\) as \(R\) increases, using the derivatives of \(U_{R,L}\) and the original tail bounds. The self-interaction is \(O(R^{-5/2})\). In the iterated limit \(R\to\infty\) followed by \(L\to\infty\), the similarity part has physical norm \(A\pi\sqrt F/(4\sqrt\Lambda)\). This is strictly below \(5400\) by the rational bounds above. Thus some smooth periodic trial satisfies both tail equations and the averaged energy equation with full residual below \(38{,}700\). This is an existence bound for the modified trial. Its core velocity is inherited from the previous approximation and the full nonlinear residual remains to be removed.

## Simultaneously fitting the nonlinear core

Return to the tail-constrained fit before either distant correction. Vary 38 real velocity coefficients at fixed period and spatial scale. There are six steady mean directions, four axisymmetric pulsations, 24 fundamental wave directions, and four directions at azimuthal wave number \(38\). Each is a curl of a potential or a purely toroidal axisymmetric field, and its leading degree is \(-5\) or faster. The code checks solenoidality and the degrees of the individual monomials. Consequently the two tail coefficients of the underlying trial stay fixed, and the degree-\(-3\) correction constructed above still applies.

For a perturbation \(v\) the exact derivative of the rotational momentum residual is

\[
L_Vv=\Lambda^2(\partial_s v+v/2+x\cdot\nabla v/2)
 +\operatorname{curl}\operatorname{curl}v
 +A\big[(\operatorname{curl}v)\times V+(\operatorname{curl}V)\times v\big].
\]

The implementation checks this derivative against a centered difference, which is exact for the quadratic residual. A meridional quadrature samples every Fourier pair that can be generated by the fitted velocity. For each pair, gradients of smooth scalar pressure modes form a finite subspace. Project the sampled residual and its derivative off these gradients and solve the resulting regularized least-squares system. The search shortens a step if the sampled projected residual grows. The sampled pressure is recomputed at the accepted velocity.

The numerical fit selects coefficients, which are then rounded to rationals. Summing the exact whole-space squared norm of the residual with these chosen pressure gradients provides an upper bound independent of the sampling grid. The code checks that each supplied pressure correction has exact zero curl and uses the reflection and conjugation symmetry for the multiplicities. [Reproduce the core fit](core_profile_fit.py)

The initial trial has a certified upper bound of \(27{,}402\) with the fitted pressure alone. Two core updates reduce that upper bound to \(27{,}038\). The normalized defect \(\Lambda^2E-4D\) is about \(-1607.058\). In the distant-correction construction the limiting cost of the averaged energy correction is bounded by \(A\pi\sqrt{1607.058}/(4\sqrt\Lambda)<5357\), while the degree-\(-3\) correction has arbitrarily small cost. Thus some trial with the first two tail equations and exact averaged energy balance has full residual below \(32{,}400\), sharpening the previous \(38{,}700\) upper bound. This bounds the residual of a constructed profile with an explicit pressure choice.

A second set of directions uses the factor \((1-t_0)^N\) in the potentials before taking their curls, and in the purely toroidal directions. This moves the correction outward without changing its leading decay. Along a ray, a monomial \(r^kz^jt_0^b(1-t_0)^N\) has its radial magnitude maximum at \(\rho^2=(k+j+2N)/(2b-k-j)\), when the angular factor is nonzero. The comparison uses powers up to \(N=32\) for the fundamental waves and retains the same pressure basis and tail constraints.

One step with the outward directions reduces the certified pressure-fitted upper bound from \(27{,}402\) to \(24{,}119\). Its normalized energy defect is about \(-1631.1573\), and the limiting annular force cost is below \(5397\). With the distant tail and energy adjustments, this gives a smooth periodic trial satisfying both far-field equations and averaged energy with residual below \(29{,}520\).

The updated fitting code evaluates the linearized convection on the quadrature grid by multiplying the sampled velocity and vorticity components. This avoids expanding every polynomial product in all 38 Jacobian columns. It checks a sampled column against the symbolic derivative, which is also checked by the exact centered difference. The accepted velocity and pressure still undergo full rational residual integration.

With the sampled Jacobian, two outward updates give a verified pressure-fitted upper bound of \(23{,}571\). The normalized energy defect is about \(-1662.13324\). The limiting cost of restoring the averaged energy in a distant annulus is below \(5448\). The arbitrarily small additional cost of correcting the second tail can therefore be chosen to give a full residual below \(29{,}020\) for a trial satisfying both tail equations and the averaged energy identity.

## Two-sided bounds after eliminating pressure

For each Fourier coefficient of the residual, fit a solenoidal test \(\psi_{m,n}\) by sampling the pressure-fitted residual against curls of smooth vector potentials. The numerical projection supplies the rational coefficients of one test in each nonempty sector. The norm and the signed pairing of this test are then evaluated in the exact whole-space integrals. This gives

\[
\frac{\left|\operatorname{Re}\langle R_{m,n},\psi_{m,n}\rangle\right|^2}
     {\|\psi_{m,n}\|_2^2}
\ \le\ \|\mathbb P R_{m,n}\|_2^2
\ \le\ \|R_{m,n}+\nabla p_{m,n}\|_2^2 .
\]

The lower bound holds because each test has exact zero divergence, so all gradients are orthogonal to it. The upper bound uses the chosen rational pressure. Both bounds are independent of quadrature error in selecting their coefficients. Squared bounds add over the orthogonal coefficients with the same conjugation and reflection multiplicities as the full residual. [Reproduce the dual and pressure bounds](profile_projection_bounds.py)

The starting tail-constrained trial has full projected residual in \([22{,}821,27{,}402]\) in the physical period-averaged norm. The fundamental group \(m=\pm19,n=\pm1\) alone contributes between \(22{,}310\) and \(22{,}885\). The steady mean group contributes between \(4{,}277\) and \(6{,}117\). For the axisymmetric second temporal harmonic the interval is wider, from \(469\) to \(12{,}062\). The lower bound of \(22{,}821\) overlaps the \(24{,}119\) upper bound of the outward-refitted trial. A comparison of those two numbers gives a tighter certified upper bound after fitting while allowing either ordering of the actual projected norms.

### Refining the pressure enclosure by radial integration

Another way to close the gap is to compute the gradient energy directly from \(q=\operatorname{div}R\). For each temporal mode,

\[
\|\mathbb P R\|_2^2=\|R\|_2^2-\|\nabla(-\Delta)^{-1}q\|_2^2 .
\]

An \(L^2\)-normalized spherical harmonic of degree \(l\) with radial source \(q_l(\rho)\) contributes

\[
\frac{2}{2l+1}\operatorname{Re}\int_0^\infty
    \overline{q_l(s)}s^{1-l}
    \left[\int_0^s q_l(r)r^{l+2}\,dr\right]ds
\]

to the gradient energy. This is the radial Green kernel \(r_<^l/[(2l+1)r_>^{l+1}]\) integrated against the two radial volume measures. Step functions on radial shells give explicit integrals of powers, with a logarithm for \(l=2\). The calculation maintains the cumulative inner integral and handles complex coefficients. The exact shell routine has been checked on a monopole, a complex monopole, and a logarithmic quadrupole shell. [Radial pressure energy routine](radial_pressure_energy.py)

For an approximation \(q_N\), the gradient-norm error is bounded by \(2\|\rho(q-q_N)\|_2\) by the dual form of the Hardy inequality. The factor two follows by integrating the divergence of \(x/\rho^2\) against the squared scalar test and applying Cauchy–Schwarz. Each trial has finitely many spherical harmonics in its divergence source, and \(q\) is smooth with \(O(\rho^{-4})\) decay. Refining the shells, increasing the outer cutoff and enclosing the radial samples therefore gives arbitrarily small weighted error. This argument gives a way to tighten the pressure brackets beyond the polynomial witnesses. The full profile calculation above uses the witnesses, and the radial routine has been verified on the explicit shell examples.

### Fitting radial pressure polynomials with an error bound

The polynomial structure also allows a direct pressure fit in each spherical harmonic. Decompose \(q=\operatorname{div}R\) into angular polynomials \((1-\mu^2)^{|m|/2}P_d(\mu)e^{im\phi}\), where \(P_d\) is the monic eigenpolynomial of degree \(d\) on the sphere and \(l=|m|+d\). The angular transformation and its squared \(L^2\) norms use rational coefficients. For a radial pressure term \(\rho^l(1+\rho^2)^{-b-in\omega}\), put \(z=b+in\omega\). Its radial Laplacian, after factoring out the same harmonic, is

\[
\rho^l (1+\rho^2)^{-b-1-in\omega}
 \left[2z(2z-2l-1)-4z(z+1)t_0\right].
\]

Fitting the radial source with these Laplacians gives a candidate \(p\) in each sector. Its coefficients are selected by minimizing \(\|\rho(q+\Delta p)\|_2\) on a radial quadrature and rounded to rationals. The exact physical-space norm is bounded using the identity

\[
\|R+\nabla p\|_2^2=\|R\|_2^2-\operatorname{Re}\langle p,\Delta p+2q\rangle .
\]

For this identity and the weighted divergence norm, the common logarithmic phase cancels in each paired radial integral. The radial factors are integrated with the same beta recurrences as the velocity residual.

At degree \(l\) the gradient error has a stronger bound than the angle-independent Hardy estimate. The radial Hardy estimate gives \(\int_0^\infty \rho^2|v'|^2\,d\rho\ge\frac14\int_0^\infty |v|^2\,d\rho\). Adding the angular derivative energy yields

\[
\|\nabla(vY_l)\|_2^2\ge (l+1/2)^2\|(vY_l)/\rho\|_2^2 .
\]

Consequently, if \(q_{\mathrm{err},l}\) is the degree-\(l\) part of \(q+\Delta p\), the sum of \(\|\rho q_{\mathrm{err},l}\|_2^2/(l+1/2)^2\) bounds the remaining gradient energy in \(\|R+\nabla p\|_2^2\). Subtract it to obtain a lower bound on \(\|\mathbb P R\|_2^2\). The implementation passes pure-gradient checks at \((m,n)=(0,2)\) and \((19,1)\). [Reproduce the radial pressure fit](radial_profile_pressure.py)

For the starting profile, the radial pressure fit places the steady mode in \([4462,4528]\), compared with the earlier \([4277,6117]\). For the axisymmetric second harmonic the radial upper bound is \(1346\). Combined with the previous solenoidal test this gives \([469,1346]\), narrowing the earlier \([469,12062]\). These intervals include the multiplicity of the conjugate temporal mode.

Summing the radial enclosures gives the starting trial's full projected norm in \([22{,}988,23{,}041]\), compared with \([22{,}821,27{,}402]\) from the earlier pressure and test-field bases. The fundamental group is narrowed to \([22{,}311,22{,}312]\). The new pressure upper bound does not depend on a change to the starting velocity.

For the two-step outward-fitted velocity, the radial audit places the same fundamental group in \([17{,}743,17{,}744]\). Its actual projected contribution therefore fell by at least \(4567\). The steady group lies in \([3937,4671]\), the axisymmetric second temporal harmonic in \([0,4977]\), and the axisymmetric fourth harmonic in \([0,1]\).

The full improvement can be verified by replacing the original pressure in just the axisymmetric second harmonic. Let \(g_j\) be the gradients in the original pressure basis for that sector, \(G_{ij}=\langle g_i,g_j\rangle\), and \(b_i=\langle R,g_i\rangle\), using the real inner product on the complex Fourier coefficient. Completing the square shows that the smallest squared norm in the original pressure span is \(\|R\|^2-b^T G^{-1}b\). At \((m,n)=(0,2)\), the Gram matrix entries are exact rationals. The same beta integrals bound the loads and raw norm. This gives a lower bound of \(10{,}083\) on the original span's residual norm in that sector, including the conjugate mode. Subtract its exact squared lower bound from the original global squared upper bound \(23{,}571^2\), then add the squared radial pressure upper bound \(4977^2\) for that sector. Azimuthal and temporal orthogonality gives a new upper bound of \(21{,}879\) for the outward fit's full projected norm. The starting profile's lower bound of \(22{,}988\) then proves a full reduction of at least \(1109\). [Reproduce the pressure-span replacement](pressure_span_improvement.py)

Use the radial fitted pressure for the starting velocity and keep this pressure choice during the two distant velocity corrections. The tail adjustment is arbitrarily small in the residual norm, and the limiting averaged-energy adjustment still costs less than \(5340\), since \(4D-\Lambda^2E<1594\) before the tail adjustment. This gives a full residual below \(28{,}400\) for a trial satisfying both tail equations and the averaged energy identity.

## Enforcing the energy identity at every phase

Let \(E(s)\) and \(D(s)\) denote the energy finite part and dissipation at phase \(s\), with spatial integrals divided by \(\pi^2\). The energy subtraction at radius \(R\) is the energy of the leading trace inside that radius, integrated with its logarithmic phase. Write it as \(I_H(R,s)=\int_0^R h(s-2\log r)\,dr\). It obeys \(2\partial_s I_H-I_H+R\partial_R I_H=0\), by integrating the derivative of \(r h(s-2\log r)\). For the full energy integral \(I(R,s)\), testing the similarity derivative against the velocity gives \(\partial_s I/2-I/4+R\partial_R I/4\). The two terms involving the velocity error at radius \(R\) converge using a differentiable tail expansion with error \(O(R^{-3})\). The viscous, convective and pressure boundary terms vanish when the pressure has degree \(-2\) decay. An exact periodic profile with this decay consequently satisfies

\[
2\Lambda^2 E'(s)-\Lambda^2 E(s)+4D(s)=0.
\]

For a trial, define the smooth periodic function

\[
e_*(s)=\frac4{\Lambda^2}(1-2\partial_s)^{-1}D(s)-E(s).
\]

The inverse on a temporal Fourier coefficient of frequency \(n\omega\) multiplies it by \((1-2in\omega)^{-1}\). If \(e_*\) is strictly positive at every phase, an annular correction can match the full energy identity. Choose an unused even azimuthal multiple \(m\) of \(19\), larger than any wave number in the trial after the second-tail repair. The spherical tangent field \(X=x\times\nabla Y\) with \(Y=\operatorname{Re}[(x_1+ix_2)^m]/|x|^m\) is solenoidal and has the required azimuthal and reflection symmetries. Its radial multiple

\[
W_{R,L}(x)=c_L\,\rho^{-3/2} f\big((\log \rho-\log R)/L\big)X(x)
\]

has squared spatial norm \(1\) in the \(\pi^2\) normalization, for a constant \(c_L\) independent of \(R\). Set \(d_{R,L}=\|\nabla W_{R,L}\|_2^2/\pi^2=O(R^{-2})\) at fixed \(L\). Orthogonality in azimuth applies at every phase, so adding \(\sqrt{e(s)}W_{R,L}\) adds exactly \(e(s)\) to the energy and \(d_{R,L}e(s)\) to the dissipation. Choose the unique periodic solution of

\[
\bigl(1-4d_{R,L}/\Lambda^2-2\partial_s\bigr)e=(1-2\partial_s)e_*.
\]

At large \(R\), \(e\) converges to \(e_*\) with its derivatives and is positive. Both are invariant under a half-period shift by the combined rotation and phase symmetry, so the correction preserves that symmetry. A sufficiently distant degree-\(-3\) tail correction changes \(E\) and its phase derivatives by \(O(R^{-1})\) and \(D\) by \(O(R^{-3})\), so strict positivity can be checked before the tail repair. The annulus preserves both repaired tail coefficients.

For fixed \(L\), put \(g=\sqrt e\). The similarity derivative of the correction has one radial factor \(f(g'-g/4)\) and another \(f'g/(2L)\), with zero cross term by \(\int f f'=0\). The viscous and convective residual changes vanish as the inner radius grows. Thus the limiting additional physical force norm as \(R\to\infty\) and then \(L\to\infty\) is

\[
A\pi\sqrt\Lambda\left(\frac{\overline{e_*}}{16}+\overline{\frac{|e_*'|^2}{4e_*}}\right)^{1/2}.
\]

The bar denotes a period average. The new term measures the cost of changing the correction energy in phase, and it vanishes for a constant \(e_*\).

To check positivity, cross terms of velocity or vorticity components at the same azimuthal index contribute at temporal frequency \(n\omega\). Separate the angular integral exactly. The radial factors are \(\rho^{2p}(1+\rho^2)^{-b-i\sigma}\), where \(\sigma=n\omega\). At \(b=p\), subtract \(\rho^{-2i\sigma}\) and integrate by parts to replace the term by the convergent integral with exponent \(b+1+i\sigma\), multiplied by \(-2(b+i\sigma)/(1-2i\sigma)\). For \(b\ge p+1\) all the radial integrals are rational complex multiples of

\[
I_*(\sigma)=\frac{\sqrt\pi}{2}\frac{\Gamma(1/2+i\sigma)}{\Gamma(1+i\sigma)}.
\]

The common factor follows by the beta integral and the gamma recurrence in integer shifts. The reflection identity gives \(|I_*(\sigma)|^2=\pi\tanh(\pi\sigma)/(4\sigma)\) for \(\sigma>0\). Since \(\tanh(\pi\sigma)<1\), each coefficient can be bounded with exact rational arithmetic without estimating its complex phase. The same bound applied to the differentiated Fourier terms bounds the time-varying force cost. [Reproduce the phase energy calculation](phase_energy.py)

For the starting tail-constrained profile the rational bounds give \(30.07083327949<e_*(s)<30.07083327951\) at every phase and \(\sup_s|e_*'(s)|<1.69\cdot 10^{-10}\). The limiting annular force norm is below \(5334\). The radial pressure bound is below \(23{,}041\), and the tail correction can be taken sufficiently distant to give a smooth trial with full residual below \(28{,}375\), both tail equations, and the energy identity at every phase. If the supplied pressure is required to match the second tail explicitly, the pressure difference at degree \(-2\) can be added with a distant cutoff. Its gradient has norm \(O(R^{-3/2})\). The remaining momentum residual still needs to be removed to obtain an unforced solution.

For the saved two-step outward fit, the same calculation gives \(31.36100446227<e_*(s)<31.36100446269\) at every phase and \(\sup_s|e_*'(s)|<7.16\cdot10^{-9}\). The limiting annular force norm is below \(5448\). With the revised pressure upper bound of \(21{,}879\), the two corrections give a smooth trial with full residual below \(27{,}327\) and the energy identity at every phase. This outward fit also has a verified inverse bound on the high angular sectors, preserved by taking both corrections sufficiently far out. [High angular inverse](ShootingProfileCertificate.md#solving-the-discarded-angular-equations-with-an-energy-estimate) · [Rational checkpoint](outward-fit-candidate.json)

### The distant residual adds in squares

Fix a center with its second tail repaired and an annular width \(L\). Write the dimensionless change in the unprojected momentum residual from the energy annulus as \(\delta R_R\), where \(R\) is its inner radius. This change is supported outside \(R\) and has bounded \(L^2_{s,x}\) norm as \(R\to\infty\). With \(\mathbb P\) the orthogonal Leray projector,

\[
\langle\mathbb P R_0,\mathbb P\delta R_R\rangle
=\langle\mathbb P R_0,\delta R_R\rangle\longrightarrow 0,
\]

since the fixed projected center residual has vanishing \(L^2\) norm outside growing balls. In the limit the change consists of the similarity derivative of the solenoidal annular velocity because its viscosity and convection terms tend to zero. Thus the projected change has the same limiting norm as the similarity change. The identical orthogonality argument works for the full residual with any fixed fitted pressure, including a pressure tailored to the second far-field equation.

Let the inner radius grow, then the logarithmic width, and then take the second-tail repair arbitrarily far out. If the projected center residual is bounded above by \(U\) and the limiting phase-energy cost by \(K_E\), the final norm is bounded by \((U^2+K_E^2)^{1/2}\) up to an arbitrarily small error. The strict rational inequalities \(21{,}879^2+5448^2<22{,}548^2\) and \(23{,}041^2+5334^2<23{,}651^2\) give full residual bounds of **22,548** for the outward fit and **23,651** for the starting trial after both tail equations and the energy identity at every phase have been enforced.

The phase-energy cost is optimal among azimuthally orthogonal, compactly supported outer repairs with vanishing dissipation. In the normalization above, suppose such a repair \(W_R(s)\) has energy \(e_R(s)\), dissipation \(d_R(s)\to0\) uniformly, and support outside \(R\). Let \(G=2\Lambda^2 E'-\Lambda^2 E+4D\) be the repaired center's original phase-energy defect. The phase identity implies

\[
(1-2\partial_s)e_R=(G+4d_R)/\Lambda^2 .
\]

The periodic inverse of \(1-2\partial_s\) is convolution against the future kernel \(\tfrac12e^{-t/2}\) for \(t\ge0\); hence \(e_R\to e_*\) uniformly. Pair the change in momentum residual with \(W_R\). Self convection and transport by the center have zero pairing. The remaining convection is bounded in magnitude by \(A\|\nabla V\|_{L^\infty(\rho>R)}e_R\). The similarity and viscosity pairing is \(-G/4\) by the energy identity. Cauchy–Schwarz at each phase therefore gives a limiting lower bound on the dimensionless force norm of \(\|G/(4\sqrt{e_*})\|_{L^2_s}\), with \(L^2_s\) normalized by the period. Since \(G=\Lambda^2(e_*-2e_*')\), the squared bound is

\[
\Lambda^4\left(\frac{\overline{e_*}}{16}+\overline{\frac{|e_*'|^2}{4e_*}}\right).
\]

This equals the limiting squared cost of the explicit logarithmic annulus in the same units. A core fit can reduce this limiting cost by reducing the phase-energy defect itself.

The annular change has a smaller effect in the norm of the free inverse. At fixed width \(L\), the derivative of the residual change has \(L^\infty_s L^2_x\) norm \(O(R^{-1})\) by rescaling the smooth annulus and using the differentiated center tail bounds. The free inverse on \(H=\dot H^1\) has time-uniform bound four from the free semigroup, so \(R_\omega\delta R_R\to0\) in \(C_sH\). It also tends to zero in \(L^2_s\dot H^2\): pairing the free equation in the gradient norm yields \(\|\Delta R_\omega f\|_{L^2_s L^2}\le\|f\|_{L^2_sH}\) by completing the square in the positive gradient damping term. The change in the free-preconditioned linearized convection has operator norm at most \(\|W_R\|_\infty+2\||y|\nabla W_R\|_\infty=O(R^{-3/2})\) in physical units, by Hardy's inequality and the free \(Y\to X\) bound. Thus the distant corrections can enforce phase energy without losing a strict residual or inverse bound in these free-preconditioned norms. [Free inverse and proof norms](RadialProfileCertificate.md#pressure-independent-bounds-in-the-free-inverse-norm)

### Matching energy through the leading tail

An annular correction that overlaps the existing velocity can enforce phase energy with arbitrarily small change in the differential residual itself. Let \(V\) have its two far-field coefficients repaired and suppose its degree-\(-1\) tail has nonzero leading vorticity. Choose a nonnegative smooth cutoff \(\chi(\rho/R)\), supported in a fixed radial-ratio annulus, and define

\[
W_R(s,x)=R^2\operatorname{curl}\big[\chi(\rho/R)\operatorname{curl} V(s,x)\big].
\]

This field is compactly supported and solenoidal. It obeys \(|\nabla^k W_R|=O(R^{-1-k})\) on the annulus, with the same bounds after fixed phase derivatives. All spatial inner products below use the \(\pi^2\) normalization. Define \(C_R=\langle V,W_R\rangle\), \(A_R=\|W_R\|^2\), \(I_R=\langle\nabla V,\nabla W_R\rangle\), and \(B_R=\|\nabla W_R\|^2\). Integration by parts gives

\[
C_R(s)=R^2\int\chi(\rho/R)|\operatorname{curl}V(s,x)|^2\,dx/\pi^2.
\]

In particular \(C_R(s)\ge cR\) uniformly in phase for sufficiently large \(R\). To see this, write the leading vorticity as \(\rho^{-2}\Psi(s-2\log\rho,x/\rho)\), with \(\Psi\) periodic and nonzero. On a subannulus where \(\chi\) has a positive lower bound, take the logarithmic radial width to span at least one full period of \(s-2\log\rho\). After \(\rho=Rt\), the leading contribution to \(C_R/R\) is an integral of the squared spherical norm of \(\Psi(s-2\log R-2\log t,\cdot)\) with positive weight \(\chi(t)t^{-2}\). Its lower bound is independent of phase. The differentiated degree-\(-3\) remainder gives \(O(R^{-2})\) in \(C_R/R\). For the two saved fitted profiles the leading vorticity is nonzero by exact calculation in the \((19,1)\) coefficient. Also \(C_R,A_R=O(R)\) and \(I_R,B_R=O(R^{-1})\), including fixed phase derivatives.

For a bounded desired energy change \(e(s)\), take the small root

\[
\alpha_R(s,e)=\frac{e}{C_R+\sqrt{C_R^2+A_R e}}.
\]

Then \(V+\alpha_R W_R\) changes the energy finite part by exactly \(e=2\alpha_RC_R+\alpha_R^2 A_R\). Both signs of \(e\) are allowed because the discriminant is positive for bounded \(e\) at large \(R\). The dissipation change is \(d_R(s,e)=2\alpha_R I_R+\alpha_R^2B_R\). It is \(O(R^{-2})\), with a Lipschitz bound of the same order in \(e\). Use the positive periodic inverse of \(1-2\partial_s\) to solve

\[
e=e_*+\frac4{\Lambda^2}(1-2\partial_s)^{-1}d_R(\cdot,e).
\]

This is a contraction on the uniform unit ball about \(e_*\) for sufficiently large \(R\). Its smooth solution gives the phase-energy identity exactly. In particular the differential equation for \(e\) bounds \(e'\) uniformly. The formula for \(\alpha_R\) then gives \(|\alpha_R|+|\partial_s\alpha_R|=O(R^{-1})\). If the original center has the combined half-period rotation symmetry, the scalar coefficients have half-period symmetry and the unique fixed point inherits it. The spatial symmetries are preserved by the radial cutoff and the curls.

The resulting velocity increment and its derivatives have size \(O(R^{-2-k})\) on an annulus of volume \(O(R^3)\), with the same order for one phase derivative. Its similarity contribution has \(L^2_{s,x}\) norm \(O(R^{-1/2})\). The viscous and mixed convective contributions are \(O(R^{-5/2})\), and the self contribution is \(O(R^{-7/2})\). This preserves both far-field coefficients and makes the total change in the differential residual arbitrarily small. The construction uses the linear energy pairing with the original reciprocal-distance tail. In particular, the outward fit can satisfy both far-field equations and the phase energy identity with residual below **21,879**, and the newer trace fit below **15,794**, using the strict pressure upper bounds and taking both corrections sufficiently distant. The remaining unforced momentum equation is still open.

### Preserving enstrophy balance through the distant repairs

Fix the shape, period and amplitude of a smooth center with nonzero leading vorticity. Suppose that its averaged enstrophy defect, as a function of squared length \(\lambda\), has a positive root \(\lambda_*\) and that the two far-field repairs above apply. The slope of the uncorrected defect is \(\|\nabla V\|_2^2/4>0\). On a compact positive length interval about \(\lambda_*\), the second-tail coefficients depend continuously on \(\lambda\). Their defining spherical equations are linear with the fixed period and have sources polynomial in \(\lambda\) and \(\lambda^{-1}\). Fix the same sufficiently distant cutoff for the whole interval. The energy repair then depends continuously on \(\lambda\) by its uniform contraction estimate. The phasewise derivative of the energy increment follows from its equation and has the same uniform bounds.

The repaired velocities converge to the unrepaired ones uniformly in \(L^\infty_{s,x}\), \(L^2_s\dot H^1_x\) and \(L^2_s\dot H^2_x\), locally uniformly in \(\lambda\). For the overlapping annulus these conclusions follow by integrating the bounds \(O(R^{-2-k})\). The cutoff degree-\(-3\) correction has even smaller derivative norms. In the enstrophy identity the mixed convective differences therefore tend uniformly to zero, by the uniform bounds of the centers on their velocity and weighted gradient. Thus the opposite signs of the unrepaired enstrophy defect at \(\lambda_*\pm\delta\) persist for sufficiently distant repairs at any fixed small \(\delta>0\). Continuity in length supplies a repaired root in that bracket. The momentum change remains arbitrarily small by taking the repairs far out and then narrowing the bracket. Hence a strict residual bound at a positive, exactly balanced center carries to a smooth trial enforcing both far-field identities, phase energy and averaged enstrophy simultaneously. It still requires a momentum correction to become an exact profile.

An interval containing \(\lambda_*\) suffices for the momentum comparison. Fix the dimensionless fitted pressure for all lengths in \([a,b]\). The norm of the dimensionless residual with this pressure is convex in length, because the vector residual is affine there. If the endpoint physical norms are bounded by \(U_a,U_b\), then every physical norm in the interval is bounded by \(\max(U_a,(b/a)^{3/4}U_b)\). This uses the common factor proportional to \(\lambda^{-3/4}\) in every physical norm. The exact pressure verifier's additional-length bounds use a single fitted pressure and exact drift pairings, so they can be combined this way. [Length-dependent pressure bound](verify_profile_checkpoint.py)

## Allowing the leading trace to vary

The outward fit preserved all of the leading trace. A further basis varies its angular shape while fixing the real spherical pairing of the fundamental \((m,n)=(19,1)\) component with its checkpoint value. The latter has squared norm about \(0.1692786653\) with sphere measure divided by \(4\pi\). In each direction subtract a multiple of one pivot direction to set this pairing to zero exactly. Cauchy–Schwarz then bounds the new fundamental trace norm below by the checkpoint norm. The 39 resulting directions have exact zero divergence and only odd radial decay degrees. Each fitted trace requires recomputing the degree-\(-3\) equation from its own quadratic source. The fit samples the nonlinear convection during line search and verifies the accepted candidate by exact polynomial integration. [Trace-constrained fit](trace_profile_fit.py)

The trace fit enlarges the pressure basis in the axisymmetric second harmonic from 12 to 42 gradients. It includes all of the earlier gradients and extends both their radial and vertical polynomial powers. This addresses the sector where radial pressure gave the largest confirmed change in the full enclosure. Every added basis vector has exact zero curl.

The two sampled trace updates with this basis accepted full steps and multiplied the sampled norm by approximately \(0.79390\) and \(0.85556\). The product is about \(0.6792\). The accepted rational selection has exact zero divergence and exactly the original prescribed angular pairing. Its leading fundamental trace changes. The exact pressure integral gives a physical residual upper bound below \(15{,}794\), with the calculated bound approximately \(15{,}793.4972\). The previous outward fit's fundamental group alone was bounded below by \(17{,}743\), so the new trace reduces the full projected residual by at least \(1949\). The second-tail equation is repaired in 19 Fourier pairs and the solenoidal correction preserves every leading coefficient. The uncorrected phase-energy target is in \((30.87133061,30.87133067)\) with derivative below \(9.64\cdot10^{-7}\). The orthogonal energy annulus has limiting force below \(5405\). The repair overlapping the leading tail has arbitrarily small force cost. [Rational trace selection](trace-fit-candidate.json)

## Varying the period while preserving incompressibility

The saved rational profile admits a frequency family with exact divergence zero. For a nonaxisymmetric mode, set the azimuthal component of the vector potential to zero and take \(A_z=rV_r/(im)\) and \(A_r=-rV_z/(im)\). The radial and vertical curl components then recover \(V_r,V_z\). The divergence relation gives the azimuthal component. These potentials are smooth across the axis because the radial powers after multiplying by \(r\) meet the Fourier regularity of the relevant Cartesian components. For the time-dependent axisymmetric poloidal part in this fitted family, the azimuthal potential has form \(rzP(t_0)\). The zero-power-of-\(z\) terms in \(-V_r\) recover \(rP(t_0)\) by differentiating that potential in \(z\). The azimuthal velocity can be carried separately as a solenoidal swirl. Steady modes remain fixed.

Set the phase to \(n[\theta-\omega\log(1+|x|^2)]\) before taking each curl. The recovered potentials reproduce the checkpoint exactly at \(\omega=17.5\). The velocity envelopes are affine in \(\omega\), retain odd radial powers and preserve the rotation symmetries. The angular pairing with the original fundamental trace is affine too. Exact arithmetic gives values about \(0.1690350\) and \(0.1695223\) at \(\omega=16.5\) and \(18.5\), respectively, so it exceeds \(0.16\) throughout that interval. The differential residual envelope is at most cubic in \(\omega\): the free drift multiplies the affine velocity by at most one more power, the double curl adds at most two, and the nonlinear term multiplies a quadratic vorticity by an affine velocity. This yields a family for period optimization while keeping both the leading cancellation and solenoidality. [Rational frequency family](frequency_profile.py)

The frequency-only scan of the verified trace fit gave sampled projected scores \(3859.393\) at \(\omega=17.5\) and \(3637.152\) at \(\omega=16\) after exactly restoring the fixed angular pairing. A separate joint step in shape and frequency gave score \(3717.438\) at \(\omega=16.5\). The joint step differentiates the full projected sample residual with respect to frequency, including the pressure basis at both adjacent frequencies. It recomputes the pressure projection during line search. The independent exact check gives the joint selection a physical projected residual below \(15{,}212\) and repairs the second-tail equation in 19 Fourier pairs. Its fundamental leading vorticity is nonzero, so the phase-energy repair through the leading tail retains the strict bound \(15{,}212\). [Joint step](joint_frequency_fit.py) · [Verified joint checkpoint](joint-fit-candidate.json)

## Corrections from the dominant Fourier residuals

Starting from the rational detuning at \(\omega=16\), the four largest sampled residual sectors are \((19,1),(0,0),(0,2),(38,2)\), including reflection and conjugation multiplicities. They account for about \(97\%\) of the squared sampled norm. In each sector, solve a small least-squares problem for the free similarity operator on curls of solenoidal potentials. The trial response velocities start at degree \(-3\) or faster, so they preserve the entire degree-\(-1\) trace. Axisymmetric bases include higher odd vertical powers of the potential, and the nonaxisymmetric modes satisfy the same rotation and half-period symmetries as the center.

Use the four rational free responses as velocity directions. Recompute their full nonlinear Jacobian action about the current center and solve for four update amplitudes. The line search evaluates the full sampled residual, including all Fourier modes generated by the new velocity. After selection, a separate exact expansion and pressure fit certify the physical residual and recompute the second-tail condition. This step targets the dominant modes while retaining the coupled momentum equation in the selection. [Modal response fit](modal_response_fit.py)

The first modal step reduced the sampled score from \(3637.152\) to \(3234.334\), a factor of about \(0.88925\). Two further steps with one response per sector gave \(3201.425\) and \(3201.124\). The last change is under \(0.01\%\), so the expanded run splits the response into separate axial and azimuthal potential groups and separate vertical parities where permitted. Each group also includes higher vertical powers and additional radial scales. Both saved profiles preserve the entire detuned leading trace exactly.

The independent rational pressure integration for the two-step profile at \(\omega=16\) and \(\Lambda^2=53\) proves a strict physical projected residual upper bound of **13,136**. The degree-\(-3\) repair was checked in 19 Fourier pairs, and the leading fundamental vorticity is nonzero. Taking the degree-\(-3\) repair and the overlapping energy annulus sufficiently far out preserves the same strict upper bound while imposing both far-field equations and the phase energy identity. [Verified two-step checkpoint](modal-fit-candidate.json)

At fixed frequency and fixed sampled pressure projection, the projected residual along a rational direction is quadratic in its step parameter. The norm squared is a quartic. Its coefficients come from the initial sampled residual, the evaluated full step, and the linearized action. Search the stationary points and endpoints on \([0,2]\), round the selected step to a rational, and evaluate it again against the zero and full steps. The expanded run uses this rule. The exact checkpoint verifier remains the test for the physical residual. [Quartic step evaluation](profile_interpolation.py)

## Varying the physical length scale

For fixed dimensionless \(V(s,x)\), define the unit-viscosity trial in physical similarity coordinates by \(W(s,y)=(A/\Lambda)V(s,y/\Lambda)\). Put \(\lambda=\Lambda^2>0\) and \(D_sV=\partial_s V+(V+x\cdot\nabla V)/2\). After removing the common factor \(A/\Lambda^3\), the rotational-form momentum residual is

\[
R_\lambda=\lambda D_sV+\operatorname{curl}\operatorname{curl}V
        +A(\operatorname{curl}V)\times V.
\]

The Leray projection commutes with this spatial dilation. In physical period-averaged \(L^2\), the squared norm is \(A^2\lambda^{-3/2}(a\lambda^2+2b\lambda+c)\), with \(a,b,c\) from the norms and pairing of the two projected terms. The sampled least-squares pressure has the same linearity in \(\lambda\). If \(a,c>0\), the unique positive minimizer is \((b+\sqrt{b^2+3ac})/a\). This follows by differentiating, which gives a positive scalar times \(a\lambda^2-2b\lambda-3c\). The code evaluates the selected rational scale again on the sample grid. The independent exact check can use any rational \(\lambda>0\). It recomputes the second-tail target with its \(1/\lambda\) factor and uses a rational lower bound for \(\Lambda\) in the physical residual upper bound. [Length-scale fit and exact obstruction](length_scale_fit.py) · [Exact norm check](verify_profile_checkpoint.py)

The physical leading reciprocal-distance coefficient retains its magnitude as \(\Lambda\) varies. In mode \((m,n)\), converting the logarithmic dimensionless phase back to the physical radius multiplies the coefficient by \(e^{2in\omega\log\Lambda}\). One global shift of similarity time compensates for every one of these factors. The two far-field and phase-energy repairs can therefore use the rescaled center with the same nonzero physical trace normalization.

The expanded rational profile has sampled score \(3164.6732\) at \(\lambda=53\), down from \(3201.1242\) for the two-step modal profile. Varying \(\lambda\) in the expanded profile gives \(14751803/62500\) and reduces its sampled physical residual to about \(64.53\%\) of the value at \(53\). On the two-step profile the selected rational scale is \(57179181/250000\), with a ratio of about \(65.58\%\). Exact integration of the fitted pressure at the expanded scale gives a strict physical residual upper bound of \(14{,}826\). The previous modal checkpoint still has the stronger certified upper bound \(13{,}136\). [Expanded rational checkpoint](expanded-fit-candidate.json)

At this expanded scale, a separate pressure calculation resolves the \((19,1)\) azimuthal and temporal sector and its symmetric partners. An exact bound on the divergence of the pressure-corrected residual gives a projected norm between \(7381\) and \(7382\) for those modes. The other sectors contribute additional nonnegative squares. [Radial pressure calculation](radial_profile_pressure.py)

A single pressure calculation can also bound the same shape at several lengths. Write \(P\) for the Leray projector, fix a reference \(\lambda_0>0\) and put \(\delta=\lambda-\lambda_0\). Since \(D_sV\) is solenoidal, the dimensionless identity is

\[
\|P R_\lambda\|^2=\|P R_{\lambda_0}\|^2+
2\delta\langle R_{\lambda_0},D_sV\rangle+
\delta^2\|D_sV\|^2.
\]

The two additional terms have rational integral enclosures and need only modes present in the velocity. Only the first term needs the pressure estimate. This transfers one strict reference upper bound to every requested positive length using the physical squared scaling \(A^2\lambda^{-3/2}\). The calculation also works within a selected set of Fourier sectors. [Shared pressure verifier](verify_profile_checkpoint.py)

The length choice affects the core differently from the differential residual. At \(A=459,\omega=16\), the expanded checkpoint at squared lengths \(53\) and \(14751803/62500\) gives sampled period-averaged Gaussian derivative norms of \(14.3393\) and \(0.8459\). The axisymmetric share of the derivative square rises from \(12.49\%\) to \(99.96\%\), while the sampled Gaussian norm of the nonaxisymmetric velocity falls from \(0.8384\) to \(0.0009913\). These are physical similarity norms with spatial weight \(e^{-|y|^2/8}\). A \(40\)-by-\(16\) grid and a \(64\)-by-\(24\) grid agree to about \(0.13\%\) for the derivative norms. The regularity theorems give necessary core gaps with constants depending on the Type I bound. This computation provides diagnostics for comparing lengths. [Gaussian core probe](phase_core_probe.py) · [Core regularity conditions](ProfileTail.md#time-dependence-in-the-core)

There is an exact obstruction for this fixed shape at every length scale, even if arbitrary velocity corrections are allowed sufficiently far out. Take the \((19,1)\) mode of \(\operatorname{curl}R_\lambda\) and evaluate its radial component at \((r,z)=(3/4,0)\), after removing the unit complex phase. Since \(\sqrt{1+r^2+z^2}=5/4\), both the intercept and the slope of each of the two real coefficient equations are rational. The required values of \(\lambda\) differ exactly, with approximate values \(-3700.6790\) and \(-35.1864\). A pressure gradient has zero curl, and a correction supported outside this radius leaves both equations unchanged. Further changes to the core shape are therefore necessary to obtain an unforced solution from this trial. [Exact obstruction script](length_scale_fit.py)

The obstruction persists when the common velocity amplitude varies as well. The dimensionless curl is affine in \((\lambda,A)\). At the same Fourier pair and point, the real and imaginary radial component equations have a nonzero rational determinant. Their unique solution is approximately \(A=-947.3084,\ \lambda=-140.2713\), and substitution into the real azimuthal component leaves an exactly nonzero defect, approximately \(2.91186\). Thus the three equations are inconsistent even if both parameters were allowed to range over all real numbers. [Two-parameter exact check](length_scale_fit.py)

The independent averaged enstrophy equation gives \(\lambda=4(A\overline{T_0}-\overline{Z_0^2})/\overline{Y_0^2}\). At \(A=459\), the sampled value for the expanded shape is about \(-47.15\). The sampled nonlinear enstrophy production has the wrong sign for a positive amplitude, so the fit checks the opposite sign as well. Along the sampled balance, write \(|A|/459=\alpha_*+x\) with \(x>0\), where \(\alpha_*\) is the threshold set by viscosity and \(\lambda\) is proportional to \(x\). The squared physical residual is proportional to \((\alpha_*+x)^2(a x^2+2b x+c)/x^{3/2}\). Its stationary condition is cubic and can be tested with the existing polynomial search. [Enstrophy identity](ProfileTail.md#a-continuation-test-from-the-lamb-vector)

At \(\omega=16\) and \(A=459\), exact integration on the expanded checkpoint gives \(e_0\in[1453.85078,1453.85079]\) and \(g/4\in[30.83263,30.83264]\), in the \(\pi^2\)-normalized pairing \(e_0+\lambda g/4\). The necessary squared length therefore lies in \([-47.15298,-47.15297]\). Using the enstrophy test in the physical momentum norm gives a rigorous residual lower bound of \(5398\) at every positive length for this fixed shape and amplitude. [Exact enstrophy calculation](length_scale_fit.py)

On a finer grid the sampled production divided by viscous dissipation at \(A=459\) is about \(-0.0136893\), so the negative-amplitude branch requires \(|A|>33529\) even to obtain a positive squared length. The sampled minimum on that branch has \(A\approx-53646.67\), \(\lambda\approx27.91\), and physical residual over \(18{,}000\) times the expanded trial's sampled residual at \(A=459,\lambda=53\). The exact three-component obstruction applies to this branch as well when the velocity is nonzero.

## Axial deformation of the profile

For an axial stretch \(S=\operatorname{diag}(1,1,\eta)\), \(\eta>0\), set \(V_\eta(s,y)=S V(s,S^{-1}y)\). This preserves divergence, all prescribed rotation symmetries, and the radial tail degrees. It changes the angular shape. For \(x=S^{-1}y\), \(b=\eta^2\), and \(N=(V\cdot\nabla_x)V\), the chain rule gives

\[
\Delta_y V_\eta=S(\Delta_h+b^{-1}\partial_z^2)V,
\qquad (V_\eta\cdot\nabla_y)V_\eta=SN.
\]

In the pairing with \(\Delta_y V_\eta\), the gradient part of the advective form vanishes in the \(y\) variables. In the \(x\) variables, the component weights are \((1,1,b)\) and the common volume factor is \(\eta\). Consequently the production divided by \(\eta\) is

\[
b\langle\Delta_h V_z,N_z\rangle
+\langle\Delta_h V_h,N_h\rangle+\langle\partial_z^2 V_z,N_z\rangle
+b^{-1}\langle\partial_z^2 V_h,N_h\rangle,
\]

where the brackets include the phase average and \(h\) in the subscripts denotes the two horizontal components. The squared gradient and Laplacian norms divided by \(\eta\) are Laurent polynomials in \(b\) from the same derivatives. These formulas allow a single set of moments to test the averaged enstrophy condition across aspect ratios. The expanded trial at amplitude \(459\) gives a negative sampled enstrophy length at each of the nine squared aspect ratios \(0.125,0.25,0.5,0.75,1,1.5,2,4,8\). At \(b=1\) the advective-form calculation gives about \(-47.1557\), within \(0.0018\) of the rotational-form result. [Axial deformation probe](aspect_ratio_probe.py)

## Two pressure-independent tests of the core

At \(\lambda=53\), take the unprojected residual's phase-average pairing with \(-\Delta V\) for the enstrophy defect. Its derivative in a velocity direction \(U\) is the sum of the pairings of \(-\Delta U\) against the current residual and \(-\Delta V\) against its linearization. Add the resulting scalar linear constraint to the Gram fit. Along the rational step the defect is cubic, whereas the projected squared momentum residual is quartic. The line search tests enstrophy roots and stationary values inside the interval where the sampled momentum residual does not exceed its input value. [Enstrophy-conditioned fit](modal_response_fit.py)

On the \(32\)-by-\(12\) fitting grid the fundamental group \((19,1)\) contributes about \(96.4\%\) of the starting enstrophy defect. On the independent \(40\)-by-\(16\) grid, the selected update reduces that defect from \(988220.54\) to \(925493.84\), about \(6.35\%\). The projected momentum score on the finer grid changes from \(3164.6732\) to \(3164.7934\), a relative increase of about \(0.0038\%\). The raw sums include the quadrature grid size, so comparisons across grids use ratios or the appropriate common measure factors. [Enstrophy-fit checkpoint](enstrophy-fit-candidate.json)

The expanded checkpoint has exact spherical leading helicity \(h/(4\pi)\approx-20.69142\). Rational beta integration gives \(k/\pi^2\in[211.87383,211.87384]\). The necessary helicity length \(4k/h\) lies in \([-32.16895,-32.16894]\). At amplitude \(459\) this pairing certifies a physical momentum residual of at least **3573** at every positive length, for the fixed expanded shape. The sign alone excludes this shape at every nonzero amplitude. [Helicity derivation](ProfileTail.md#the-helicity-balance-for-a-reciprocal-distance-tail) · [Exact helicity check](helicity_profile_probe.py)

The best verified two-step modal checkpoint has the same leading helicity. Its bulk pairing satisfies \(k/\pi^2\in[205.30560,205.30561]\), so its helicity length lies in \([-31.17170,-31.17169]\). The uniform physical residual lower bound for that fixed shape at amplitude \(459\) is **3563**. [Two-step checkpoint](modal-fit-candidate.json)

Allowing one steady swirl and its curl to change the shape at \(\lambda=53\) matches the sampled helicity to about \(7.3\times10^{-8}\) on the \(32\)-by-\(12\) grid. In the tested powers and sample steps, the smallest sampled momentum residual needed to do so is about \(13.70\) times the original. This motivates changing the helicity in the fundamental Fourier group with a curl of the original velocity weighted by a radial cutoff. [Steady swirl fit](helicity_core_fit.py) · [Localized vorticity fit](vorticity_response_probe.py)

For cutoff powers 2, 5, 10 and 20, the sampled derivative of \(k/\pi^2\) is negative. The smallest sampled bulk helicity attainable along these single directions is about \(76.58\) for the fundamental-only test and \(31.05\) when the cutoff acts in all modes. Since the leading helicity is negative, every tested direction still requires a negative length at its best point. A parity split in the fundamental mode gives two directions with zero self-helicity and a strictly negative mixed term. This allows either sign of helicity through their product while preserving the full leading trace. [Parity-separated fit](helicity_core_fit.py)

At \(A=459,\lambda=53\), the selected fundamental pair at cutoff power two raises the sampled projected momentum norm by \(31.30\%\) while matching the sampled helicity to \(6.4\times10^{-9}\). The sampled enstrophy defect rises from \(592484\) to \(2664773\). Jointly balancing length and amplitude on a different pair gives \(\lambda\approx53.226\) and \(A\approx8842.62\) on the independent \(40\)-by-\(16\) grid. Its projected momentum norm is about \(342\) times the norm of that adjusted shape at the original amplitude and length. A fixed-amplitude test with variable length found no positive length satisfying both balances at the grid of first coefficients for either parity at cutoff power two. These are sampled tests of the indicated perturbation pairs. [Helicity core fit](helicity_core_fit.py) · [Independent balance probe](balance_profile_parameters.py)

The direct enstrophy derivative supplies a second response in each retained basis block. Write \(Q=-\Delta\), \(L=\lambda D_s-\Delta\), and \(F=LV+A\Omega\times V\) before projection. For a direction \(W\) the derivative of the sampled enstrophy pairing is

\[
\langle QW,F\rangle+\langle QV,LW\rangle+
A\langle \operatorname{curl}W,V\times QV\rangle+A\langle W,QV\times\Omega\rangle .
\]

The last two products are assembled once in each tested Fourier sector by cyclic permutation of the scalar triple product. This gives a basis direction fitted in the same projected free-response Gram matrix as the momentum direction. A joint line search still checks the actual nonlinear defect under the sampled momentum cap. [Modal fitter](modal_response_fit.py)

At \(A=459,\lambda=53\) and frequency \(16\), the augmented fit on the \(32\)-by-\(12\) grid uses three sectors. Its selected step is \(8047126657/10^{10}\). On the independent \(40\)-by-\(16\) grid the sampled projected score decreases from \(3164.6732\) to \(2740.5986\) and the sampled enstrophy defect from \(988220.5440\) to \(590790.8147\). This is a decrease of about \(13.40\%\) and \(40.22\%\), respectively. Rational integration gives the strict full residual upper bound \(11245\) when pressure selection uses samples of the unexpanded velocity products. Sampling the expanded rational residual to select pressure gave the loose upper bound \(291697\) for the same velocity. Both choices use exact integration after pressure selection. The first bound persists under the second-tail and phase-energy repairs by nonzero leading vorticity in \((19,1)\). [Augmented fit checkpoint](enstrophy-adjoint-fit-candidate.json)

A second step gives \(2572.2093\) for the sampled projected score and \(507347.6845\) for the sampled enstrophy defect on that same finer grid. The combined reductions from the expanded checkpoint are about \(18.72\%\) and \(48.66\%\), respectively. At \(\lambda=53\) the second checkpoint also has a certified upper bound of \(8527\) on the physical projected residual for the \((19,1)\) sector and its symmetry partners. The other sectors are outside that enclosure. [Second augmented checkpoint](enstrophy-adjoint-step2-candidate.json)

For a second numerical check, test the residual after the free inverse with the adjoint basis in \((0,0),(0,2),(19,1),(38,0),(38,2)\). On the \(40\)-by-\(16\) grid the sampled dual norms divided by the full sampled velocity gradient norm are \(1.39538\), \(1.06305\), and \(0.95275\) for the expanded checkpoint and the two augmented steps. This uses a finite span of adjoint tests and meridional quadrature. [Sampled dual check](preconditioned_profile_residual.py)

A fixed velocity normalization also stays nonzero through these two updates. Use the \((19,1)\) velocity of the expanded checkpoint as a test in the gradient inner product, with the original self-pairing normalized to one. At common frequency and length, exact integration gives normalized pairings in \([0.84131804,0.84131805]\) and \([0.79275487,0.79275488]\) for the two updated checkpoints. This is a bounded linear functional on the averaged homogeneous gradient space. A uniform positive lower bound would be needed along a convergent sequence. [Velocity normalization criterion](ProfileFourier.md#compactness-with-a-velocity-normalization)

At squared lengths \(45,53,60,80\), the second checkpoint gives certified fundamental-sector residual upper bounds \(8930,8527,8294,7959\). The same pressure fit is used at all four lengths. The Gaussian derivative and nonaxisymmetric velocity norms are separate sampled measures. [Core probe](phase_core_probe.py)

| Squared length | Fundamental-sector upper bound | Gaussian phase derivative | Gaussian nonaxisymmetric velocity |
| ---: | ---: | ---: | ---: |
| 45 | 8930 | 16.78 | 0.995 |
| 53 | 8527 | 11.21 | 0.636 |
| 60 | 8294 | 8.20 | 0.438 |
| 80 | 7959 | 4.21 | 0.164 |

A third step at squared length \(53\) was compared on the finer grid with a separate step at squared length \(45\), each initialized from the second checkpoint. The common-scale momentum and enstrophy scores both favor the third checkpoint at \(53\). The third step changes the sampled weighted velocity dual fraction by only \(0.00011\). The shorter fit retains a larger nonaxisymmetric core and has a larger weighted velocity fraction. The physical rescalings to the same reference units are \((53/\lambda)^{3/4}\) for momentum and \((53/\lambda)^{3/2}\) for enstrophy. Every column in this comparison uses numerical quadrature. [Third checkpoint](enstrophy-adjoint-step3-candidate.json)

| Fit | Momentum score | Absolute enstrophy score | Gaussian nonaxisymmetric velocity | Relative weighted velocity dual |
| --- | ---: | ---: | ---: | ---: |
| Second at 53 | 2572.21 | 507347.68 | 0.636 | 0.42527 |
| Third at 53 | 2540.71 | 478862.63 | 0.597 | 0.42517 |
| Separate step at 45 | 2704.47 | 541006.32 | 0.924 | 0.48949 |

Changing the fit objective to the finite weighted velocity dual reveals a tradeoff. Starting from the third checkpoint, orthonormalize the sampled weighted adjoint actions in five sectors, and apply the same coefficients to their residual pairings. Four sector fits on the \(32\)-by-\(12\) grid select the factor \(13792955551/10^{10}\) along their joint direction. The independent \(40\)-by-\(16\) grid gives the following scores. Both weighted measures are computed in a finite test space. The relative measure uses the separate regularized Gram fit and divides by the candidate's own weighted velocity norm. [Direct weighted fit](modal_response_fit.py) · [Independent dual check](preconditioned_profile_residual.py)

| Fit | Momentum score | Absolute enstrophy score | Weighted dual score | Relative weighted dual |
| --- | ---: | ---: | ---: | ---: |
| Third checkpoint | 2540.71 | 478862.63 | 0.03854 | 0.42517 |
| Direct weighted update | 4319.43 | 1427298.87 | 0.02237 | 0.16861 |

The earlier modal checkpoint with the best verified full momentum bound gives a sampled relative dual of \(0.49347\), and the earlier joint checkpoint gives \(0.73232\) at its frequency \(16.5\). The steady axisymmetric group dominates both. The full mild-defect norm needs an upper bound before any of these fits can be used in a certificate.

### Changing the rotational order at fixed phase and core scale

For a coefficient of azimuthal order \(m>0\), let \(m'\) be the corresponding order in the new cyclic group. Multiply its radial and vertical cylindrical components by \((r\sqrt{t_0})^{m'-m}\), with \(t_0=(1+r^2+z^2)^{-1}\). Define the new azimuthal component by exact solenoidality,

\[
U_\phi'=\frac{ir}{m'}\left(\partial_r U_r'+r^{-1}U_r'+\partial_z U_z'\right),
\]

where the derivatives include the radial phase. Angular order changes without changing the radial decay powers, and negative orders are supplied by the reflection and conjugation identities. On the symmetry axis, the leading power \(r^{m'-1}\) of \(U_r'\) gives \(U_\phi'=iU_r'\) to leading order, so the apparent singular Cartesian coefficient at order \(m'+1\) cancels. The script checks the full Cartesian radial powers and the exact divergence algebra. Apply one rational multiplier to all nonaxisymmetric modes to match the sampled Gaussian core norm. From the earlier modal checkpoint at \(\lambda=53,\omega=16\), order \(7\) requires multiplier \(252971838239/10^{14}\) and retains Gaussian nonaxisymmetric velocity \(0.92961\). This remapped trial is a starting point for residual tests. [Reproduction](rotation_order_probe.py) · [Rotation-order bound](WeightedVelocityCertificate.md#a-quantitative-bound-on-cyclic-rotation-orders)

The matched \(40\)-by-\(16\) quadrature yields the following comparison. Both rows use the same frequency, viscosity, amplitude, length, and Gaussian core normalization. The order-seven checkpoint reduces the sampled momentum and enstrophy scores substantially, while the finite weighted velocity score drops by about one percent. The exact pressure verifier, with pressure selected from sampled unexpanded velocity products, gives a strict physical projected residual upper bound of **2989** in all sectors. It also checks the second-tail repair in 19 Fourier pairs. Exact calculation gives nonzero leading vorticity in \((7,1)\) and no degree-\(-2\) velocity terms. Taking the second-tail correction and the phase-energy annulus sufficiently far out therefore retains the strict bound \(2989\) with both tail equations and the phase-energy identity imposed. [Order-seven checkpoint](rotation-order7-candidate.json) · [Energy repair through the leading tail](#matching-energy-through-the-leading-tail)

| Cyclic order | Momentum score | Absolute enstrophy score | Weighted velocity dual score |
| ---: | ---: | ---: | ---: |
| 19 | 3201.12 | 1083971.27 | 0.04543 |
| 7 | 729.88 | 8326.70 | 0.04490 |

Exact angular integration gives the ratio of the nonaxisymmetric trace norms in \([0.00676,0.00678]\), order seven divided by nineteen. Thus the matched core leaves the wave in the far field substantially weaker. A separate remap uses the factor \((1-t_0)^j\) before recomputing the azimuthal component. The factor tends to one at infinity. Interpolating two adjacent powers fits the Gaussian core after normalizing the trace, which controls both measures while varying the order. These two normalizations compare the remaps and impose no condition on an exact profile.

The trace-matched trial uses windows with powers five and six and puts fraction \(34439885443/40000000000\) on the higher power. The rational wave multiplier \(1459690117/3906250000\) matches the original trace norm within \(10^{-11}\) relative error by exact spherical integration. Its Gaussian core norm is \(0.9296135\) on the matched finer grid. On that grid, the momentum score is \(2879.15\), the absolute enstrophy score is \(730435.06\), and the weighted velocity dual is \(0.04558\). Relative to order nineteen this lowers the first two scores by about \(10.1\%\) and \(32.6\%\), respectively. The weighted score increases by about \(0.3\%\). [Trace-matched checkpoint](rotation-order7-matched-trace.json)

For the core-only order-seven profile, the coarse frequency scan at frequencies \(6,10,13,16\) gives nonlinear enstrophy production between \(0.139\) and \(0.161\) times viscous dissipation at the input amplitude. In every case the sampled fixed-shape enstrophy equation would require a negative squared length. Exact integration at frequency \(16\) puts its only enstrophy root in \([-63.62955,-63.62954]\). In the dimensionless integration convention with \(\pi^2\) removed, the enstrophy defect is in \([14.07931,14.07932]\) at zero squared length and the coefficient of squared length is in \([0.22127,0.22128]\). The physical projected momentum residual is at least \(397\) at every positive length for this fixed shape and amplitude. [Length and enstrophy checks](length_scale_fit.py)

A subsequent mixed fit combines the projected momentum and weighted velocity objective with equal relative weight, selecting a step by the sampled enstrophy condition. The rational step along its proposed direction is \(209045513/2500000000\). On the independent \(40\)-by-\(16\) grid, the physical momentum estimate changes from \(2995.24\) to \(2921.05\), the normalized production ratio rises from \(0.10345\) to \(0.11053\), and the physical weighted dual score falls from \(9.76489\) to \(9.26352\). Its leading trace is exactly unchanged and the sampled nonaxisymmetric core drops from \(0.92961\) to \(0.86677\). The exact full momentum upper bound is **2914** with the second-tail repair checked in 19 pairs. [Fit and diagnostics](modal_response_fit.py) · [Diagnostic comparison](profile_diagnostics.py)

Keeping all 18 steady axisymmetric directions separate through the full linearization gives a more effective update at the same core and trace. The \(28\)-by-\(10\) fit uses the mixed objective and selects the rational step \(924093229/2000000000\). Every oscillatory coefficient and every leading trace coefficient is exactly unchanged. On the independent \(40\)-by-\(16\) grid the physical momentum estimate falls from \(2995.24\) to \(2872.39\) and the absolute enstrophy score from \(8326.70\) to \(6590.64\). Production divided by viscous dissipation rises from \(0.10345\) to \(0.23313\). With pressure gradients in the weighted dual denominators, the sampled physical dual estimate falls from \(10.37540\) to \(7.67898\). The pressure-free sampled dual had given \(6.49447\) for the fit, below the rigorous \(7.557231\) lower bound already obtained from the steady sector with pressure tests. Full rational pressure integration certifies a physical momentum residual strictly below **2861**. The exact second-tail correction in 19 pairs and the phase-energy correction preserve that strict bound when made sufficiently distant. [Steady-flow checkpoint](rotation-order7-steady-fit.json) · [Weighted lower bound](RadialProfileCertificate.md#the-full-weighted-norm-from-adjoint-tests-and-gradients)

Changing only the steady mode throughout this finite support cannot give an exact profile. The index \((14,2)\) uniquely maximizes \(m+n\), so its self-interaction alone contributes at \((28,4)\), where the linear terms are absent. At frequency \(16\), with the dimensionless convection amplitude factored out, the real radial component of the curl of this interaction at \((r,z)=(3/4,0)\) exceeds \(10^{-12}\) by exact rational evaluation. The result survives every nonzero overall amplitude and every positive squared length, since neither can cancel this coefficient. A correction that solves all equations must change the extremal wave or introduce additional modes. [Exposed-mode obstruction](ProfileFourier.md#an-obstruction-at-an-exposed-fourier-mode)

Reconstructing that wave from its fixed vector potential as the frequency varies gives velocity coefficients affine in frequency. The convection followed by its curl has degree at most four in frequency after factoring out the common radial phase. Exact interpolation at five integer values shows that the real and imaginary radial defect components at \((3/4,0)\) are both linear in frequency and have constant polynomial gcd. Therefore no real frequency makes the extremal interaction a gradient in this fixed potential family, at any positive squared length and any nonzero amplitude. This applies to the steady-only fits because the extremal wave is unchanged. [Exact interpolation and gcd witness](exposed_mode_obstruction.py)

A further mixed fit uses the steady sector, the fundamental, and the previously missing \((28,4)\) group. It adds a nonzero coefficient in that group and preserves the exact leading trace and solenoidality. On the independent \(40\)-by-\(16\) grid the physical momentum estimate changes from \(2872.39\) to \(2796.89\), the pressure-augmented weighted dual estimate from \(7.67898\) to \(7.17575\), and the absolute enstrophy estimate from \(6590.64\) to \(6577.13\). The Gaussian nonaxisymmetric core falls from \(0.92961\) to \(0.90207\), and the ratio of nonlinear enstrophy production to dissipation falls from \(0.23313\) to \(0.20909\). These comparisons use sampled quadrature. Introducing this harmonic removes the specific missing-linear-term argument at \((28,4)\) and adds further equations at larger harmonics. [High-harmonic checkpoint](rotation-order7-mixed-high-wave.json) · [Sampled comparison](profile_diagnostics.py)

Rational integration with a fitted pressure for \((28,4)\) gives an upper bound of \(0.0027734\) before the update and \(0.0028022\) after it. Pressure-independent exact solenoidal pairings give lower bounds \(0.0000586\) and \(0.0000520\). Spherical decomposition and the radial pressure error bound resolve the overlapping intervals. The tighter intervals are \([0.00006188,0.00008622]\) before the update and \([0.00025530,0.00026226]\) after it. The physical projected residual in the intended sector increases by a factor of at least \(2.96\). [Selected-mode test](verify_profile_checkpoint.py) · [Radial pressure verifier](radial_profile_pressure.py)

The separate swirl-only adjustment preserves all the waves and the leading trace. Its sampled enstrophy defect at squared length \(53\) is only \(10.15\) on the fine grid, while its sampled physical momentum and weighted velocity defects rise to \(7280.30\) and \(30.79\). Exact integration gives an enstrophy coefficient of squared length in \([0.43645,0.43646]\) and a zero-length intercept in \([-22.0964,-22.09639]\), with the common \(\pi^2\) removed. Thus the exact enstrophy balance occurs at squared length in \([50.62666,50.62667]\), whereas the fixed squared length \(53\) still has a positive defect. The high-mode obstruction holds throughout that enstrophy-balanced branch with the extremal wave fixed. [Steady swirl fit](swirl_enstrophy_fit.py) · [Exact length test](length_scale_fit.py)

### Direct evaluation of the steady mild equation on the axis

Azimuthal and temporal averaging of the stress leaves only conjugate pairs, so the product of rational coefficient fields can be evaluated without the oscillatory phase. On the axis the average projected response is vertical. Write \(d\) for the vector from a source point to the dilated output, \(G_t\) for the heat kernel, and \(I_p(t,d)=\int_t^\infty s^{-p}G_s(d)\,ds\). For a symmetric averaged stress tensor \(T\), differentiation of the heat kernel and Newton potential gives the vertical convolution kernel contraction

\[
-\frac{G_t(d)}{2t}(Td)_z
-\frac{I_3(t,d)}8d_z(d^\top T d)
+\frac{I_2(t,d)}4\bigl(2(Td)_z+\operatorname{tr}(T)d_z\bigr).
\]

This follows from \(\mathcal O_{ij}=\delta_{ij}G_t+\partial_i\partial_j\int_t^\infty G_s\,ds\). At an axial output, \(d\) lies in the source's radial and vertical plane. The code projects the stress at all angular and time harmonics before evaluating the formula. It computes \(I_p\) by the half-integer incomplete-gamma recurrence away from zero and by its positive convergent series near zero. A centered radial Gaussian times a constant tensor can be subtracted from the sampled stress. Its convolution with the derivative kernel vanishes at the center by oddness. Isotropic stresses cancel in the evaluation, and the reflected profile gives zero on the axis at height zero. [Axial evaluator](axis_mild_probe.py)

With a \(72\)-by-\(36\) meridional grid and 192 heat intervals, a comparison without centered subtraction gave axial velocity defects at heights one, two and four of \((-2.84,2.56,17.53)\) for order seven and \((-2.65,2.93,18.18)\) for order nineteen. The uncentered coarser order-seven values were \((-5.20,-1.02,14.65)\), so these numerical values are grid-sensitive. The large positive defect at height four persists and is consistent with the steady group remaining an obstacle in the weighted adjoint tests. A certified pointwise bound would require validated quadrature of this integral.

At height four the order-seven values after centered Gaussian subtraction are \(17.01\) and \(18.91\) on the coarse and fine grids. The subtraction changes the quadrature error while leaving the integral unchanged. The sampled mean velocity there is \(3.86\), so even the sign of the necessary cancellation between velocity and response is absent in these numerical evaluations.

On the finer grid with centered subtraction, the steady-flow update changes the axial mild defects at heights one, two and four from \((-2.64,4.14,18.91)\) to \((1.70,7.97,18.17)\). The pointwise check at height two worsens despite the lower sampled weighted dual norm. These quadrature values have no certified error bound.

### A single rotating branch

Keep only the modes with \(m=kn\), where \(k\) is the original cyclic order. This retains the steady axisymmetric velocity and one rotating branch with its complex conjugate. Rescale its nonaxisymmetric modes by one rational constant to match the original Gaussian core norm. At frequency \(\omega\), the phase \(m\phi+n\omega s\) then represents rigid rotation by rate \(-\omega/k\) in similarity time. The logarithmic radial phase is part of the stationary rotating-frame velocity. The selected fields remain exactly solenoidal and all quadratic products stay on the same line of Fourier indices. The mean pressure uses both vertical parities after removal of the opposite rotating branch. [Rotating-branch probe](rotating_frame_probe.py) · [Pointwise certificate with rotation](WeightedVelocityCertificate.md#allowing-a-rotation-in-the-similarity-symmetry)

One can also vary the similarity coefficient \(g\) in the authors' continuation equation, which replaces the free drift by \(\partial_s+(1-g)+g y\cdot\nabla\). Its required leading velocity decay exponent is \(\sigma=(1-g)/g\). In the rational branch, multiply each velocity potential and the explicit steady swirl by \(t^{(\sigma-1)/2}\) with \(t=(1+|y|^2)^{-1}\), then recompute the curls. Use the spatial chirp \(t^{in\omega/(2g)}\), leaving the temporal factor \(e^{in\omega s}\) at its original frequency. This keeps solenoidality exactly and makes both the real and imaginary leading free drift cancel. On a radial coefficient \(t^b r^k z^j\) with its chirp removed, the drift then has coefficients

\[
\bigl(1-g+g(k+j-2b)\bigr)t^b r^k z^j
+\bigl(2gb+in\omega\bigr)t^{b+1}r^k z^j .
\]

The global enstrophy pairing of the free drift is \((1-3g/2)\int|\nabla V|^2\), by integration by parts for \(g<2/3\) and averaging over one rotation. This again eliminates squared length from a sampled diagnostic when there is a positive root. The construction recovers the rational checkpoint and its original drift exactly at \(g=1/2\). The off-target equations are continuation tests for input shapes. [Similarity rate probe](similarity_rate_probe.py) · [Alpöge–Buckmaster, Appendix C.3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

On the newer order-seven checkpoint at fixed frequency \(6\), the \(36\)-by-\(14\) quadrature gives the following comparisons after eliminating squared length through the sampled enstrophy pairing.

| Similarity rate | Squared length | Projected momentum | Imaginary part of the first phase pairing |
| ---: | ---: | ---: | ---: |
| 0.48 | 30.6875 | 3319.72 | 0.53449 |
| 0.5 | 35.6257 | 3254.99 | 0.50316 |
| 0.502 | 36.1308 | 3252.01 | 0.49993 |
| 0.505 | 36.8925 | 3248.68 | 0.49506 |
| 0.515 | 39.4658 | 3247.15 | 0.47867 |
| 0.53 | 43.4330 | 3271.47 | 0.45384 |

On this one fixed-potential continuation, the scale responds noticeably and the small reduction in raw momentum at intermediate rates leaves substantial phase defects. A continuation of solutions would need to vary the shape as well.

At frequency \(16\), the \(32\)-by-\(12\) quadrature gives the following results after core normalization within each source. The physical mean-flow deformation still needs to be fitted. In this family the period-averaged energy and enstrophy identities are scalar equations because spatial rotation preserves their constituent integrals at each time.

| Source of rotating branch | Angular speed | Sampled momentum score | Sampled enstrophy defect |
| --- | ---: | ---: | ---: |
| Order seven, matched core | \(-16/7\) | 535.29 | 4861.04 |
| Order seven, matched core and trace | \(-16/7\) | 2341.50 | 436505.33 |
| Order nineteen reference | \(-16/19\) | 2488.07 | 634708.63 |

In the core-matched order-seven branch, frequencies \(6,10,13\) give momentum scores \(534.43,534.61,534.86\) on the same \(32\)-by-\(12\) grid. At frequency \(6\), a steady-only update using both vertical parities lowers the momentum score from \(456.68\) to \(408.49\) on its fitting grid of \(28\)-by-\(10\). The selected fraction is \(4714241517/5000000000\), and the core is preserved exactly because all wave coefficients stay fixed. On the independent \(40\)-by-\(16\) grid the momentum score falls from \(688.82\) to \(613.37\) and the absolute enstrophy defect rises from \(7595.39\) to \(9385.77\). Exact pressure integration with conjugation multiplicities and both mean pressure parities gives a full physical momentum residual strictly below **2500**. The exact second-tail check repairs five Fourier pairs. The leading vorticity is nonzero and the degree-\(-2\) velocity coefficients vanish, so the distant second-tail and phase-energy corrections preserve this strict bound and the rigid rotation. [Rotating-frame checkpoint](rotation-order7-rigid-steady-fit.json) · [Steady fit](rotating_frame_probe.py) · [Exact verifier](verify_profile_checkpoint.py)

Exact enstrophy integration at fixed shape, amplitude \(459\), and frequency \(6\) gives a length coefficient in \([0.23135,0.23136]\) and an intercept in \([16.52834,16.52835]\), after dividing both by \(\pi^2\). The only possible squared length lies in \([-71.44065,-71.44064]\). The same identity gives a physical projected residual lower bound of \(408\) uniformly over positive lengths at that fixed shape. At length squared \(53\), the pressure-augmented adjoint calculation in the steady sector alone gives a rigorous lower bound of \(5.011263\) for the weighted velocity defect. [Exact enstrophy calculation](length_scale_fit.py) · [Weighted defect calculation](preconditioned_profile_residual.py)

Keeping the shape and frequency fixed and letting the amplitude vary gives a viscous square in \([17.37260,17.37261]\), with the same factor removed. Subtracting the intercept and dividing by \(459\) encloses the nonlinear production per unit amplitude in \([0.00183934,0.00183937]\). The exact integral expressions narrow the amplitude threshold for positive squared length to \([9444.90784,9444.90785]\). A \(32\)-by-\(12\) midpoint fit had estimated the threshold at \(16792.41\), showing substantial quadrature error in this small difference of large pairings. [Rational length and amplitude calculation](length_scale_fit.py)

The enstrophy-compatible scales form the line \(\lambda=d(x-x_0)\), where \(x\) is absolute amplitude, \(x_0>0\) is the threshold, and \(d>0\) is the ratio of absolute production per unit amplitude to the length coefficient in the enstrophy equation. The sign of the amplitude is fixed by the sign of production. For a divergence-free steady test, the dimensionless residual pairing along the line has the form \(B+(x-x_0)C\). If exact integration gives \(B\ge b>0\) and \(C\ge0\), the physical projected residual is bounded below by

\[
\frac{\pi b}{\|q\|_* d^{3/4}}\frac{x}{(x-x_0)^{3/4}},
\]

where \(\|q\|_*^2\) is the dimensionless squared test norm divided by \(\pi^2\). The fourth power of the amplitude factor has its minimum \(256x_0/27\) at \(x=4x_0\). If \(\min(b/x_0,C)\) has a positive lower bound, use the stronger pairing lower bound proportional to \(x\). Then the fourth power to minimize is \(x^8/(x-x_0)^3\), with minimum \(8^8x_0^5/(27\cdot5^5)\) at \(x=8x_0/5\). The test may be selected by quadrature because the sign and norm checks use exact integration. For the saved rigid shape, the coarsely rounded enclosures give a uniform physical projected residual lower bound of \(142{,}500\) over the entire enstrophy-compatible line. Carrying the exact rational enclosures through the same calculation gives **142,508**. [Amplitude-line verifier](length_scale_fit.py)

Replacing the midpoint quadrature with Gauss–Legendre quadrature on the same \(32\)-by-\(12\) grid estimates the threshold at \(9444.90865\). A \(44\)-by-\(18\) grid gives \(9444.90772\), within \(0.00013\) of the exact enclosure. Both sampled enstrophy-balanced amplitudes are about \(15091\) with squared length \(44.89036\), and their sampled physical residuals are more than \(724\) times the initial score. These values are fitted approximations. The uniform rational lower bound applies to exact balance. [Gauss–Legendre fit](length_scale_fit.py)

At fixed rotation speed \(-6/7\), remapping the rigid waves to cyclic orders \(2,3,5\) while matching the sampled Gaussian core gives momentum scores \(471.44,471.47,471.55\) on a \(32\)-by-\(12\) Gauss–Legendre grid, versus \(471.74\) at order seven. The corresponding enstrophy defects are \(5503.44,5503.60,5506.43\), versus \(5527.74\). The full nonaxisymmetric leading trace norm drops to \(3.08\%\), \(7.02\%\), and \(29.42\%\) of the reference. These small diagnostic changes come with a substantially different far field. [Solenoidal angular remapping](rotation_order_probe.py) · [Rotating diagnostics](rotating_frame_probe.py)

An independent \(40\)-by-\(16\) Gauss–Legendre check of the coupled midpoint fit with harmonics two and four gives a change of \(609.00390\) to \(609.00489\) in the momentum score and \(9212.89614\) to \(9212.18988\) in the absolute enstrophy defect. A separate Gauss–Legendre fit with steady, fundamental and second-harmonic directions and a ten percent linear enstrophy target selects the zero step under the momentum cap.

The rigid mean admits swirl corrections of both vertical parities. At fixed squared length \(53\), the \(32\)-by-\(12\) Gauss–Legendre swirl fit selects a root of the sampled quadratic enstrophy equation with momentum ratio \(1.75637\). The saved correction is exactly solenoidal and preserves every wave coefficient and the complete leading trace. The independent \(44\)-by-\(18\) grid gives an enstrophy defect of \(0.001840\) versus \(11400.959\) for the original shape. Exact enstrophy integration certifies a squared-length root in \([52.99998,52.99999]\) at the same amplitude \(459\). [Enstrophy-oriented swirl checkpoint](rotation-order7-rigid-enstrophy-swirl.json) · [Swirl fit](swirl_enstrophy_fit.py)

Exact pressure integration gives strict physical residual bounds of \(4392\) and \(4391\) at squared lengths \(52.99\) and \(53.01\), respectively, with a common dimensionless fitted pressure. The uniform bound on the bracket is strictly below \(4393\), since \(4391(5301/5299)<4393\). The second-tail repair checks five signed Fourier pairs, the degree-\(-2\) velocity coefficient vanishes, and the leading vorticity is nonzero. The repaired-length argument then gives a smooth rigidly rotating trial with physical momentum residual strictly below **4393**, both far-field equations, phase energy and exact enstrophy balance together. The core curl obstruction at \((28,4)\) persists since both repairs act outside the tested region. [Enstrophy-preserving repair](#preserving-enstrophy-balance-through-the-distant-repairs) · [Exact residual verifier](verify_profile_checkpoint.py)

On a shape with a positive enstrophy length, the length can be eliminated during a follow-up fit. The sampled global enstrophy equation is affine in squared length \(\lambda\); implicit differentiation along a velocity direction gives \(\dot\lambda=-\partial_V E/\partial_\lambda E\). For projected dimensionless momentum \(R\), the derivative of the physical objective vector includes \(\dot\lambda(\partial_\lambda R-3R/(4\lambda))\). Along a rational shape step the sampled momentum at fixed length is quadratic, its enstrophy pairing cubic, and the coefficient of length in that pairing quadratic. Thus the sampled balancing length for each trial can be computed from those polynomials, before exact verification of the selected shape. [Fit with the enstrophy length eliminated](rotating_frame_probe.py)

An update using the steady, fundamental and second-harmonic directions selects squared length \(67.0101417831\). On the independent \(44\)-by-\(18\) Gauss–Legendre grid the physical momentum score is \(0.94879\) times that of the swirl starting point and the absolute enstrophy defect is \(0.15497\) at the fitted length. The exact enstrophy root is in \([67.00930,67.00931]\). The physical nonaxisymmetric Gaussian velocity norm falls from \(0.83151\) to \(0.52216\) on a separate \(36\)-by-\(14\) grid, even though the leading trace shape is preserved exactly. The length change shifts the overall radial phase of the physical leading trace and preserves its angular norm. [Updated rigid shape](rotation-order7-rigid-balanced-varied-shape.json)

At amplitude \(459\) and frequency \(6\), exact pressure integration gives strict physical momentum bounds of \(4168\) at squared length \(67\) and \(4167\) at \(67.02\) using a common dimensionless pressure. The convexity estimate gives a uniform bound strictly below \(4169\) since \(4167(67.02/67)<4169\). The five signed second-tail systems were checked, the degree-\(-2\) coefficients vanish and the leading vorticity is nonzero. Thus sufficiently distant repairs give a rigidly rotating trial with physical momentum residual **below \(4169\)** and both far-field equations, phase energy and exact averaged enstrophy. The bound \(4167\) also holds at the single unrepaired squared length \(67.00930\). [Enstrophy-preserving repairs](#preserving-enstrophy-balance-through-the-distant-repairs) · [Exact pressure verifier](verify_profile_checkpoint.py)

In the fit with a core constraint, also set the directional derivative of \(\sqrt\lambda\int e^{-\lambda|x|^2/8}|V_{\mathrm{nonaxis}}|^2\,dx\) to zero. The line search requires at least \(98\%\) of the starting sampled physical core norm. It selects squared length \(59.4302241169\). The physical momentum score on the independent \(44\)-by-\(18\) grid is \(0.96180\) times that of the swirl starting point, with signed enstrophy defect \(-0.79544\). The physical Gaussian core increases from \(0.83151\) to \(0.92646\) on that grid. The checkpoint is exactly solenoidal and has the same dimensionless leading trace. Exact pressure integration at the selected length gives a strict physical residual bound of \(4225\). [Core-constrained shape](rotation-order7-rigid-balanced-core-fit.json) · [Core-constrained balance](rotating_frame_probe.py)

The exact enstrophy root lies in \([59.43478,59.43479]\). The common-pressure endpoint bounds at \(59.42\) and \(59.44\) are \(4225\) and \(4224\), and \(4224(59.44/59.42)<4226\). The two far-field repairs and the phase-energy repair therefore give an exactly enstrophy-balanced rotating trial with physical momentum residual **below \(4226\)**. Its nonaxisymmetric Gaussian velocity norm remains **above \(0.920\)** by the strict Gaussian bound and the uniform decay of the distant corrections. [Enstrophy-preserving repairs](#preserving-enstrophy-balance-through-the-distant-repairs) · [Exact Gaussian core bounds](#exact-gaussian-core-bounds)

Two additional core-constrained steps on a \(36\)-by-\(14\) Gauss–Legendre grid multiply the sampled momentum residual by \(0.99919\) and \(0.99955\). The sampled core increases on each step. The small reductions motivate trying additional steady-flow directions.

With 40 steady directions and the same core constraint, the extended fit changes the squared length to \(51.8180859574\). On an independent \(44\)-by-\(18\) Gauss–Legendre grid, the physical momentum score is \(0.95496\) times that of the first core-constrained candidate, and the enstrophy defect is \(0.62889\). The steady group contributes about \(99.4\%\) of the squared momentum score. Both the exact leading trace and solenoidality were checked. [Extended steady checkpoint](rotation-order7-rigid-balanced-extended-mean.json)

The exact enstrophy root lies in \([51.81407,51.81408]\). With the same fitted dimensionless pressure the strict physical momentum bounds are \(4033\) at \(\lambda=51.80\) and \(4032\) at \(\lambda=51.8180859574\). Their convexity estimate gives a uniform bound below \(4034\) on this bracket since \(4032(51.8180859574/51.80)<4034\). The Gaussian norm is above \(1.057\) throughout the bracket because the norm at the right endpoint is at least \(1.057271\) and \((51.80/51.8180859574)^{1/4}1.057271>1.057\). The five signed second-tail systems were checked, the leading vorticity is nonzero and the degree-\(-2\) terms vanish. The repairs yield a smooth rigidly rotating trial with **momentum residual below \(4034\)** and **Gaussian nonaxisymmetric norm above \(1.057\)**, satisfying both far-field equations, phase energy and averaged enstrophy. [Enstrophy-preserving repairs](#preserving-enstrophy-balance-through-the-distant-repairs) · [Gaussian core bounds](#exact-gaussian-core-bounds)

One additional steady-only step leaves all nonaxisymmetric coefficients exactly equal and changes the squared length to \(51.1460781047\). On the independent grid its physical momentum score is \(0.99366\) times that of the extended fit and the signed enstrophy defect is \(0.62414\) at the selected length. [Steady-only step](rotating_frame_probe.py)

The pressure-augmented weighted velocity dual uses both vertical parities for the mean of a rigid branch. At the stated physical lengths, the selected sectors \((0,0),(7,1),(14,2)\) give sampled physical scores \(27.4781\) for the swirl-balanced seed, \(22.3807\) for the first core-constrained update and \(20.1442\) for the lower-core shape at length squared \(67.0093\). The scores for the extended fit and for its steady-only continuation are \(25.2568\) and \(26.6671\), respectively, even though the full raw momentum score falls between these two fits. The mean dominates in each comparison. These are sampled values over a finite set of adjoint tests. [Rigid weighted-dual diagnostics](preconditioned_profile_residual.py)

The weighted shape update differentiates the same finite dual frame at both nearby lengths, while using the exact-in-step sampled polynomial for enstrophy to choose lengths in the line search. In dimensionless coordinates the adjoint denominator uses \((1+\lambda|x|^2)\), and the physical conversion contributes a factor \(\lambda^{1/4}\) to the norm at fixed amplitude. The frame and pressure correction are recomputed at each proposed length. An independent grid and the raw momentum norm test a step selected by this objective. [Weighted shape fit](rotating_frame_probe.py) · [Physical norm conversion](RadialProfileCertificate.md#a-dual-test-in-the-weighted-velocity-norm)

At amplitude \(459\), a weighted steady-only update selects a step of \(1/128\) and squared length \(51.5801621641\). The independent weighted score falls from \(25.2568\) to \(25.2258\). The independent physical raw momentum score increases by a factor \(1.00827\), while the fitting-grid Gaussian core rises by a factor \(1.00753\). Exact comparison confirms that the nonaxisymmetric coefficients are identical. The improvement in the weighted test is small, and the two momentum metrics again select different directions.

At fixed shape the exact averaged enstrophy equation gives \(\lambda(A')=\lambda(A)(A'-A_{\rm th})/(A-A_{\rm th})\), with \(A_{\rm th}\) the positive-length threshold. On the independent \(44\)-by-\(18\) grid the retuned core-constrained shape selects amplitude \(346.737208\), with raw momentum score \(0.88157\) times its enstrophy-balanced score at amplitude \(459\). The earlier coupled shape selects amplitude \(323.273286\), with ratio \(0.83466\). The extended steady shape selects amplitude \(376.337553\), with ratio \(0.93046\). Exact bounds on \(\lambda(459)\) and \(A_{\rm th}\) give the new root enclosures \([29.72899,29.72900]\), \([29.22053,29.22055]\) and \([30.67602,30.67603]\), respectively. The exact momentum bounds at these new amplitudes are a separate calculation. [Amplitude and length fit](length_scale_fit.py)

At amplitude \(323.273286\), exact pressure integration gives strict bounds of \(3476\) at squared lengths \(29.22\) and \(29.221\) with the same dimensionless pressure. Since \(3476(29.221/29.22)<3477\), the physical bound is strictly below \(3477\) throughout the bracket, including the exact enstrophy root. The Gaussian nonaxisymmetric norm lies in \([1.201154,1.204049]\) at the right endpoint. The lower bound transports to a strict \(1.201\) throughout the bracket. The five signed second-tail checks still apply at the retuned amplitude. The repaired trial thus has **momentum residual below \(3477\)** and **Gaussian nonaxisymmetric norm above \(1.201\)** with both far-field equations, phase energy and averaged enstrophy. [Retuned shape](rotation-order7-rigid-balanced-varied-shape.json) · [Exact verifier](verify_profile_checkpoint.py)

At amplitude \(376.337553\), the extended steady shape has a strict residual bound of \(3752\) at squared length \(30.676012\) and \(3751\) at \(30.69\) with one common dimensionless pressure. This bracket contains the exact enstrophy root and gives a uniform physical bound below \(3753\), since \(3751(30.69/30.676012)<3753\). The Gaussian norm is in \([1.873846,1.883020]\) at the right endpoint, giving a strict lower bound of \(1.873\) throughout the bracket. The same five signed tail checks apply. Thus a second repaired trial has **momentum residual below \(3753\)** and **Gaussian nonaxisymmetric norm above \(1.873\)** with all four balances. [Extended steady shape](rotation-order7-rigid-balanced-extended-mean.json) · [Gaussian core verifier](gaussian_core_certificate.py)

The retuned trials have substantially larger sampled steady-sector free-inverse scores in the weaker velocity weight. With 32 and 72 test directions, respectively, the coupled shape gives \(20.1421\) and \(39.6865\) before retuning, and \(38.6048\) and \(66.4861\) after retuning. The extended steady retune gives \(40.1905\) and \(70.3119\). The larger basis includes all of the earlier radial windows. These finite scores uncover a tradeoff with the raw momentum improvement and motivate checking the Hardy-weighted norm from the local-inverse criterion directly. [Weighted tests](preconditioned_profile_residual.py) · [Hardy-weighted norm](RadialProfileCertificate.md#dual-tests-in-the-hardy-weighted-velocity-norm)

With the stronger Hardy weight and the same 72 steady test directions, the corresponding sampled scores are \(338.7901\), \(355.8151\), and \(384.2906\). Dividing by the sampled Hardy norm of the whole trial gives \(1.3139\), \(1.6140\), and \(1.6419\), respectively. Exact integration of the enlarged weak and Hardy-weighted steady tests gives lower bounds of \(65.637414\) and \(350.111682\) for the first retuned trial at squared length \(29.22054\). Its exact full Hardy velocity norm is in \([220.451508,220.456395]\). Thus its full Hardy-weighted residual after the free inverse exceeds \(1.588\) times its Hardy velocity norm. The exact physical steady momentum residual lies in \([2112.675,3469.485]\). These enclosures apply at the tested length. [Weighted residual verification](preconditioned_profile_residual.py) · [Hardy velocity enclosure](hardy_center_certificate.py)

An exact split of the same steady residual gives azimuthal norm in \([1348.017,1348.018]\) and meridional projected norm at least \(2047.497\). The azimuthal component is solenoidal, and the meridional estimate uses exact pairings with an expanded set of solenoidal tests. By orthogonality the steady projected norm is at least \(2451.406\). This identifies the meridional contribution as larger even after pressure projection. [Pressure-free mean inversion](ProfileTail.md#a-fixed-point-for-the-whole-steady-mean)

A separate fit treats the steady azimuthal equation as linear for fixed poloidal mean and waves. At the same amplitude and length it uses 20 solenoidal swirl directions while preserving the full leading trace, both waves, and the entire poloidal mean exactly. On the independent grid its azimuthal score drops from \(331.96\) to \(118.29\), and the full momentum score drops from \(855.98\) to \(494.53\). The signed enstrophy defect rises from about zero to \(10546.15\), and the sampled squared length that would restore it at the original amplitude is negative. The raw momentum decrease therefore needs a separate enstrophy repair. [Steady azimuthal inverse](ProfileTail.md#solving-the-steady-azimuthal-equation-exactly)

Allowing both amplitude and squared length to vary along the sampled enstrophy equation gives a second test of that swirl direction. On a \(36\)-by-\(14\) grid every nonzero fraction of the correction tested raises the amplitude-optimized physical momentum objective. The objective rises from \(38.26564\) for a zero fraction to \(39.83193\) for a fraction of \(1/20\), to \(87.28162\) for half, and to \(5647.95008\) for the full direction. These are finite sampled tests along this one direction.

At the retuned amplitude \(323.273286\), a new update uses 40 steady directions and a first-harmonic correction while eliminating the sampled enstrophy length. The independent \(44\)-by-\(18\) grid gives a physical raw momentum ratio of \(0.95485\) relative to the retuned coupled shape, and a signed enstrophy defect of \(-4.36787\) at its selected squared length \(32.0357564168\). The exact leading trace, extremal second wave and solenoidality are preserved. Exact enstrophy integration puts the unique root in \([32.05938,32.05939]\), and the pressure-independent second-tail checks cover all five signed indices again. [Updated lower-amplitude checkpoint](rotation-order7-rigid-low-amplitude-fit.json)

The exact test with the same dimensionless pressure gives \(R(32.05)<3319\) for the physical momentum residual \(R\). The dimensionless defect is affine in \(\lambda\) before the factor \(A\lambda^{-3/4}\). Using \(\mathcal D V=V/2+(x/2)\cdot\nabla V+\partial_s V\), the rational beta integrals of \(A^2\|\mathcal D V\|_2^2\) give \(A\lambda^{-3/4}\|\mathcal D V\|_2<38\) for \(\lambda\ge32\). Thus, for \(32.05\le\lambda\le32.07\),

\[
R(\lambda)<3319(32.05/\lambda)^{3/4}+38(\lambda-32.05)\le3319.
\]

The final inequality uses concavity at \(1\) and \(3319(3/4)/32.07>38\). Exact Gaussian integration at \(32.07\) gives core norm in \([1.364762,1.379575]\). Transport on the root bracket gives a lower bound above \(1.3645\). The uniform distant repairs preserve these strict bounds. This gives a trial satisfying all four identities with **momentum residual below \(3319\)** and **Gaussian nonaxisymmetric norm above \(1.3645\)**. [Exact residual verifier](verify_profile_checkpoint.py) · [Gaussian core verifier](gaussian_core_certificate.py)

At fixed amplitude \(323.273286\) and squared length \(32.059385\), test the rotating phase by keeping the wave vector potentials fixed and recomputing their curls at each frequency. This preserves solenoidality. For the fundamental mode use \(T_k=\operatorname{curl}(t^k\Omega_{(7,1)})\), with \(t=(1+|y|^2)^{-1}\). The \(22\)-by-\(10\) sampled quadrature gives the following quadratic-to-free complex pairing ratios.

| Frequency | \(k=1\) | \(k=2\) | \(k=4\) |
| --- | ---: | ---: | ---: |
| 6 | \(0.20327+0.27387i\) | \(0.53037+0.52925i\) | \(1.12190+0.95835i\) |
| 8 | \(0.05783+0.02921i\) | \(0.32256+0.24013i\) | \(0.82139+0.58747i\) |
| 9 | \(0.00275-0.05024i\) | \(0.23827+0.14548i\) | \(0.69059+0.46596i\) |
| 12 | \(-0.09732-0.19242i\) | \(0.06736-0.02843i\) | \(0.39858+0.23939i\) |

The first coarse sampled phase appears to change sign between frequencies 8 and 9 while the other two remain positive there. Exact rational integration for \(k=1\) throughout squared lengths \([32.05938,32.05939]\) gives \([0.29521,0.29522]+i[0.13330,0.13331]\) at frequency 6, \([0.12544,0.12545]+i[-0.07895,-0.07894]\) at frequency 8, and \([0.07947,0.07948]+i[-0.12827,-0.12826]\) at frequency \(8.75\). The exact value reverses the coarse sign at 8. The \(52\)-by-\(24\) and \(64\)-by-\(30\) samples agree with the exact values at 6 and 8 to the displayed precision. At frequency 8, the exact \(k=2\) pairing is \([0.38711,0.38712]+i[0.16906,0.16907]\), and the refined \(k=4\) sample has imaginary part \(0.55768\). In the dimensionless weighted pointwise norm, a ball enclosing the normalized shape and its image must have radius at least \(0.0271776\) at frequency 8, from the mismatch of the first two exact pairings. The uniform neighborhood signs and inward shape bound remain open. [Exact pressure-free pairing script](rotating_phase_pairing.py) · [Normalized shape test](WeightedVelocityCertificate.md#a-fixed-point-test-with-amplitude-and-rotational-phase-normalized)

The sampled 72-test steady Hardy residual is \(351.4086\) for the new shape, compared with \(355.8151\) for the earlier retuned shape at their respective tested lengths. The corresponding ratios to the sampled Hardy velocity norm are \(1.6309\) and \(1.6140\). At fixed earlier shape, varying only amplitude along the enstrophy line gives a sampled minimum of \(340.1819\) among amplitudes \(323.273286,350,400,459,525,600\), at \(459\). The Gaussian core at that point is \(0.52217\), while its physical raw momentum score rises to \(4164.52\) from \(3475.94\) at \(323.273286\), where the core is \(1.20262\). [Hardy tests](preconditioned_profile_residual.py)

At amplitude \(459\), a shape update using the Hardy objective in 40 steady directions chooses a step of \(1/64\) and squared length \(66.4416508578\). All nonaxisymmetric coefficients are identical to the input shape. On the expanded sampled steady tests the physical Hardy score is \(335.5410\), with ratio \(1.2621\) to the sampled Hardy velocity norm. The corresponding input values are \(338.7901\) and \(1.3139\). Independent \(44\)-by-\(18\) quadrature gives Gaussian core \(0.52974\), compared with \(0.52217\) at the earlier squared length \(67.009305\). The local enstrophy test values at \(k=1,2,4\) decrease from \(52.64,111.95,168.61\) to \(47.59,102.99,157.91\) in that independent quadrature. The shape was selected using the weighted objective with sampled enstrophy balance. [Hardy-fit checkpoint](rotation-order7-rigid-hardy-fit.json)

Exact integration of the expanded steady tests for this Hardy-fit checkpoint gives a lower bound of \(328.490146\) for the physical Hardy-weighted residual after the free inverse. Exact radial integration with a degree-40 weight enclosure gives its full Hardy velocity norm in \([265.610674,266.126587]\). The full residual therefore exceeds \(1.234\) times the velocity norm at the tested squared length, even with the improved sampled objective. [Exact Hardy residual](preconditioned_profile_residual.py) · [Exact Hardy velocity enclosure](hardy_center_certificate.py)

Localizing the enstrophy test to \(\operatorname{curl}(t^k\Omega)\), with \(t=(1+|x|^2)^{-1}\) in dimensionless coordinates, shows an additional tradeoff in a \(44\)-by-\(18\) sample. The absolute physical pairings divided by the test norm at \(k=1,2,4\) rise from \(33.15,67.13,95.72\) for the earlier retuned shape to \(45.42,86.57,121.91\) for the new shape. The test at \(k=0\) is the global enstrophy pairing, which is set to zero by the exact length choice. The displayed local test values are at the nearby sampled lengths. Each test is solenoidal by construction, so the localized diagnostic is independent of the pressure choice.

For the earlier retuned shape, exact integration over its root bracket \([29.22053,29.22055]\) confirms normalized local enstrophy pairing magnitudes in \([33.147,33.149]\), \([67.133,67.134]\), and \([95.715,95.717]\), respectively. These are nonzero even when the global enstrophy pairing is exactly zero.

For `rotation-order7-rigid-low-amplitude-fit.json` at frequency \(6\), the same tests over squared lengths \([32.05938,32.05939]\) give exact magnitude bounds \([45.567,45.569]\), \([86.706,86.708]\), and \([122.028,122.029]\). Here the global balancing length also leaves a pressure-independent local mismatch.

An update at the same amplitude \(323.273286\) adds \(15\) times the squared residual on the sampled orthonormal span of the three fixed localized tests to the raw least-squares objective. It uses 40 steady directions and four first-wave directions, with the global enstrophy length eliminated and the sampled Gaussian core bounded below. A quarter step at squared length \(35.0155426573\) decreases that fitting objective's norm by \(1.96\%\) on the \(24\)-by-\(10\) fitting grid and leaves both extremal wave coefficients unchanged. The independent \(44\)-by-\(18\) grid decreases the raw score from \(3317.57\) to \(3287.05\) and raises the core from \(1.37281\) to \(1.48082\). Rebuilding the tests from the new vorticity gives \(47.62,89.14,122.45\), compared with \(45.57,86.71,122.03\) for the old checkpoint at its exact enstrophy length to the displayed precision. The new normalized global pairing on that independent grid is \(-3.76042\). These are sampled diagnostics at the stated lengths. [Localized enstrophy objective checkpoint](rotation-order7-rigid-local-enstrophy-fit.json)

Exact integration places this updated checkpoint's enstrophy root in \([35.61990,35.61991]\). The length coefficient after removing \(\pi^2\) is in \([0.48187,0.48188]\), and its defect at zero length is in \([-17.16437,-17.16436]\). With one common dimensionless pressure, exact physical momentum bounds at squared lengths \(35.5\) and \(35.75\) are \(3262\) and \(3249\). Put \(\theta=(\lambda-35.5)/0.25\). The affine defect and the factor \(\lambda^{-3/4}\) give, for intermediate lengths,

\[
R(\lambda)
<(1-\theta)3262(35.5/\lambda)^{3/4}
 +\theta3249(35.75/\lambda)^{3/4}.
\]

Replacing each power by its concave tangent upper bound \(x^{3/4}\le(1+3x)/4\) gives
\[
R(\lambda)<
\tfrac14((1-\theta)3262+\theta3249)
+\tfrac34(1403+(131989/2)/\lambda).
\]

This upper bound is decreasing and at \(35.6198\) is \(2899232054337/890495000<3256\). The expanded bracket \([35.6198,35.62]\) therefore has a strict uniform bound. At the right endpoint, exact Gaussian integration gives \([1.436982,1.448935]\) for the nonaxisymmetric velocity norm. On the expanded bracket its lower bound is multiplied by at least \((35.6198/35.62)^{1/4}\), leaving a strict margin above \(1.4369\). Exact checks confirm the unchanged leading trace, zero degree-\(-2\) velocity and nonzero leading vorticity. The pressure-independent second-tail repair covers five signed indices. Taking the two distant repairs far enough and retuning the squared length inside the expanded bracket gives a smooth rigid trial satisfying both far-field equations, phase energy and averaged enstrophy with physical momentum residual **below \(3256\)** and Gaussian nonaxisymmetric norm **above \(1.4369\)**. [Exact pressure and tail verifier](verify_profile_checkpoint.py) · [Exact enstrophy integration](length_scale_fit.py) · [Gaussian core verifier](gaussian_core_certificate.py) · [Uniform distant repairs](#preserving-enstrophy-balance-through-the-distant-repairs)

At the midpoint of the exact enstrophy bracket and before the distant repairs, the sampled spherical Leray norms for the mean and four conjugate wave groups are \(2462.868\), \(275.987\), \(12.1535\), \(0.1222\), and \(0.00183\). Their quadratic total is \(2478.313\), with about \(98.8\%\) of the squared norm in the steady part. The calculation uses 185 log-radial points, 54 angular Gauss–Legendre nodes, and spherical degrees through 53. The sampled steady azimuthal part alone is \(1328.402\). The small highest retained coefficients are a truncation diagnostic. This calculation has no validated quadrature bound. [Spherical Leray probe](spherical_pressure_probe.py)

The moving localized tests have an additional derivative in a shape fit. Write \(T_k(V)=\operatorname{curl}(t^k\operatorname{curl} V)\) and \(m_k=\langle F,T_k\rangle/\|T_k\|\) in dimensionless coordinates. If \(V\) varies in direction \(h\), then the derivative of the normalized pairing is

\[
\dot m_k=
\frac{\langle \dot F,T_k(V)\rangle+\langle F,T_k(h)\rangle}{\|T_k(V)\|}
-m_k\,\frac{\langle T_k(V),T_k(h)\rangle}{\|T_k(V)\|^2}.
\]

Here \(\dot F\) includes the variation of the enstrophy-balanced length. The physical conversion is \(A\lambda^{-3/4}\), so its derivative also subtracts \(3\dot\lambda/(4\lambda)\) times the physical pairing at fixed amplitude. Along a rational shape line the new test vector is affine and its squared norm is quadratic. Thus the actual local fit can use the same nonlinear line search as the raw fit, carrying the moving tests and their norm explicitly.

For a smooth field \(U\) in physical similarity coordinates, these tests also have a direct local balance interpretation. Write \(F\) for the momentum defect, \(\Omega=\operatorname{curl}U\), \(b=y/2+U\), and take a smooth radial cutoff \(\chi\) independent of \(s\). Curling the momentum equation and integrating against \(\chi\Omega\) gives

\[
\begin{aligned}
\langle F,\operatorname{curl}(\chi\Omega)\rangle
={}&\tfrac12\frac{d}{ds}\int \chi|\Omega|^2
 +\int\chi\bigl(|\nabla\Omega|^2+\tfrac14|\Omega|^2-\Omega\cdot(\Omega\cdot\nabla)U\bigr)\\
&-\tfrac12\int(\Delta\chi+b\cdot\nabla\chi)|\Omega|^2 .
\end{aligned}
\]

The \(1/4\) comes from subtracting \(\tfrac12\operatorname{div}b=3/4\) from the coefficient one of the linear vorticity term. The identity also applies to the rational weights above under the profile decay bounds. Rigid rotation makes the derivative term vanish for every radial \(\chi\). An exact rigidly rotating solution therefore has a radial flux identity at every radius \(R>0\),

\[
\int_{B_R}\bigl(|\nabla\Omega|^2+\tfrac14|\Omega|^2-\Omega\cdot(\Omega\cdot\nabla)U\bigr)\,dy
=\tfrac12\int_{\partial B_R}\bigl[\partial_r |\Omega|^2-(R/2+U\cdot\hat y)|\Omega|^2\bigr]\,dS .
\]

Integrate the smooth balance over \(B_R\) or pass to the ball indicator with radial test functions to obtain this equality. A leading vorticity trace \(\Omega=r^{-2}\Omega_\infty+O(r^{-3})\) with the differentiated tail bound makes the flux on the right equal to \(-\tfrac{1}{4R}\int_{S^2}|\Omega_\infty|^2\,d\sigma+O(R^{-2})\). The global enstrophy identity fixes only the limit of the integral as \(R\to\infty\). The finite-radius identity tests the local mismatch between vortex stretching, diffusion, and transport.

### A shifted Bernoulli identity for rigid rotation

Let \(J y=(-y_2,y_1,0)\), let \(\alpha\) be the angular speed, and write

\[
b_\alpha=U+y/2-\alpha J y,\quad
L_\alpha=-\Delta+b_\alpha\cdot\nabla,\quad
C=(Jy)\cdot U,\quad
\Pi=P+|U|^2/2+y\cdot U/2 .
\]

The rotating momentum equation is \(L_\alpha U+U/2+\alpha JU+\nabla P=0\). With \(\Omega=\operatorname{curl}U\), the Bernoulli equation gives \(L_\alpha\Pi=-|\Omega|^2-\alpha\partial_\phi P\), after moving the angular derivative of \(\Pi\) to the left. The same operator applied to \(C\) gives

\[
L_\alpha C=-\partial_\phi P-2\Omega_3.
\]

For this last equality the two rotation terms cancel because \(J\) is skew-symmetric, and the cross derivative of \(Jy\) and \(U\) in the Laplacian is \(2\Omega_3\). Thus

\[
L_\alpha(\Pi-\alpha C)
=-|\Omega|^2+2\alpha\Omega_3
=\alpha^2-|\Omega-\alpha e_3|^2 .
\]

The shift gives a pressure-independent source. Its pointwise sign still depends on the vorticity. [Pineau and Vicol, Bernoulli equation (4.3)–(4.6)](https://arxiv.org/html/2607.09619v2#S4)

There is an invariant probability density \(w_\alpha>0\) for the diffusion with drift \(-b_\alpha\) and diffusivity one. Under the reciprocal-distance bound \(|U(y)|\le M/(1+|y|)\), the generator on \(|y|^2\) is bounded above by \(6+2M-|y|^2\). Starting at the origin, the time-averaged laws are tight and every weak limit along a sequence of times tending to infinity is invariant by the Feller property and translation of the time average. Its second moment is at most \(6+2M\). For a transition over one unit of time, apply the rotation \(R_{-\alpha t}\) to the diffusion, then multiply by \(e^{t/2}\) and use the time variable \(s=e^t-1\). This removes the linear drift and yields constant diffusivity with a time-dependent drift bounded by \(M\). The Gaussian transition bounds then give a positive lower bound on the original time-one density for both endpoints in fixed balls, uniformly in \(\alpha\), and a global upper bound. At least half of the invariant probability lies in a ball of radius \(\sqrt{2(6+2M)}\). Invariance and the transition lower bound therefore give \(\inf_{B_R}w_\alpha\ge c(M,R)>0\) for any fixed \(R\), with no angular-speed dependence. [Aronson's parabolic kernel bounds](https://doi.org/10.1090/S0002-9904-1967-11830-5)

Testing the shifted equation against \(w_\alpha\) gives the exact signed relation

\[
\int |\Omega|^2 w_\alpha
=2\alpha\int\Omega_3 w_\alpha,\qquad
\int|\Omega-\alpha e_3|^2 w_\alpha=\alpha^2 .
\]

To justify the integration, test invariance against the shifted Bernoulli function times a radial cutoff. The shifted quantity and its gradient are bounded under the reciprocal-distance profile and differentiated bounds, and the rotation kills the derivative of the cutoff. The cutoff terms vanish by the invariant probability's tails. In particular \(\int|\Omega|^2w_\alpha\le4\alpha^2\) by Cauchy–Schwarz, and \(\|\Omega\|_{L^2(B_R)}^2\le 4\alpha^2/c(M,R)\). This yields a quadratic small-speed enstrophy bound, which can be combined with the local enstrophy criterion of Pineau and Vicol. The threshold still depends on the Type I envelope. [Pineau and Vicol, Proposition 3.1](https://arxiv.org/html/2607.09619v2#S3)

The third component of the vorticity equation gives another shifted quantity. Since the rotation matrix kills the axial component, \(L_\alpha\Omega_3+\Omega_3=\Omega\cdot\nabla U_3\). Thus

\[
 L_\alpha(\Pi-\alpha C+2\alpha\Omega_3)
 =- |\Omega|^2+2\alpha\Omega\cdot\nabla U_3.
\]

The invariant density has fixed absolute Fisher information \(\int |\nabla\log w_\alpha|^2w_\alpha=3/2\), independent of the rotational speed and the divergence-free velocity. To see this, test \(\Delta w_\alpha+\nabla\cdot(b_\alpha w_\alpha)=0\) against \(\log w_\alpha\) with a radial cutoff. The drift term integrates to \(\int (\nabla\cdot b_\alpha)w_\alpha=3/2\). The cutoff term from diffusion can be written with \(\Delta\chi\) against \(w_\alpha\log w_\alpha-w_\alpha\). It vanishes together with the drift cutoff term by Gaussian upper and lower bounds on the density. Those two bounds follow from the one-step Gaussian transition estimates and the Gaussian tails of the invariant law. For the latter, compare the stationary drift to the free Ornstein–Uhlenbeck drift with the same rotation and noise. Starting at zero, the two paths stay within \(2M\), yielding a uniform exponential moment for the averaged laws and their invariant limit.

Integrate the new shifted identity against \(w_\alpha\) and use \(\nabla\cdot\Omega=0\) to move the derivative off the axial velocity. For any real constant \(c\),

\[
 \int |\Omega|^2 w_\alpha
 = -2\alpha\int (U_3-c)\Omega\cdot\nabla\log w_\alpha\,w_\alpha
 \le 6\alpha^2\|U_3-c\|_\infty^2,
\]

where the inequality follows after Cauchy–Schwarz and division by the square root of the enstrophy when it is nonzero. More precisely the upper bound is \(4\alpha^2\int (U_3-c)^2|\nabla\log w_\alpha|^2w_\alpha\). As a result, at a fixed envelope cap and bounded angular speed, a sufficiently small oscillation of the axial velocity excludes a nonzero rigid profile. The estimate constrains the axial velocity itself through a weighted vorticity identity and does not require its derivative to be small. Arbitrary axial velocities are still allowed by this necessary condition.

For a smooth trial with canonical pressure, let \(F=L_\alpha U+U/2+\alpha JU+\nabla P\). The same calculation adds \(b_\alpha\cdot F\) to the shifted equation. Thus its signed circulation and enstrophy discrepancy equals \(\int b_\alpha\cdot F\,w_\alpha\). If \(F\in L^2\), the absolute discrepancy divided by \(\|b_\alpha w_\alpha\|_2\) is a lower bound for \(\|F\|_2\). This uses the invariant density of the particular trial and gives a scalar test independent of pressure gradients in the shifted differential identity.

The pressure can also be eliminated when a smooth approximate weight \(w\) is used. With \(g=L_\alpha^* w\), choose \(\psi\) with \(\Delta\psi=g\), using decay to fix the potential. Since \(-\Delta P=\partial_i\partial_j(U_iU_j)\), integration by parts gives

\[
\begin{aligned}
\int b_\alpha\cdot F\,w
={}&\int (|\Omega|^2-2\alpha\Omega_3)w
+\int \left(|U|^2/2+y\cdot U/2-\alpha C\right)g\\
&-\int U_iU_j\,\partial_i\partial_j\psi .
\end{aligned}
\]

For the normalized Gaussian weight \(\mu\) with covariance \(2I\), one has \(g=(y\cdot U)\mu/2\), which is independent of \(\alpha\). The term \((y/2)\mu\) in the test vector is a gradient and pairs to zero with the solenoidal \(F\). The remaining pressure-free scalar is a candidate test with a prescribed weight and a single scalar Poisson solve.

If the profile in the rotating frame is also periodic in similarity time, the shifted identity becomes

\[
(\partial_s+L_\alpha)(\Pi-\alpha C)
=-|\Omega|^2+2\alpha\Omega_3+\partial_s P
\]

for an exact solution. The \(\partial_s U\) terms cancel in this calculation. An enstrophy bound for the time-dependent profile would require control of the time derivative of pressure.

The axial-vorticity shift also works in the periodic rotating frame. Choose the periodic probability law \(w(s)\) of the backward-in-\(s\) diffusion, so \(\partial_s w=L_\alpha(s)^*w\). One obtains it by averaging the iterates of the one-period forward Markov map in reversed time. The comparison to the free Ornstein–Uhlenbeck process gives a uniform exponential moment. Propagation by the positive transition kernel then gives Gaussian upper and lower density bounds uniformly in phase. The entropy identity in reversed time is \(d\int w\log w/dr=3/2-\int|\nabla\log w|^2w\). Periodicity makes the phase average of the last integral exactly \(3/2\).

Write bars for the phase average including integration against \(w(s)\). Adding \(2\alpha\Omega_3\) to the shifted quantity and integrating gives

\[
 \overline{|\Omega|^2}
 =-2\alpha\,\overline{(U_3-c(s))\,\Omega\cdot\nabla\log w}
   +\overline{\partial_s P}
\]

for any bounded spatially constant \(c(s)\). The lower bound of the density on fixed balls is uniform in phase. Also, a nonzero exact relative-periodic profile with the common velocity envelope cannot have arbitrarily small local enstrophy on large balls on any phase. Small scaled velocity in \(L^\infty\) would extend the physical solution through time zero by the bounded-data lifespan estimate, contrary to the repeated nonzero profile. The envelope places a point of definite velocity inside a uniform ball. If local vorticity tended to zero on expanding balls, bounded mild smoothing and compactness would give a nonzero globally curl-free solenoidal limit with the same decay, which is impossible. Thus the left side has a positive lower bound depending on the envelope. By Cauchy–Schwarz, simultaneous smallness of \(|\alpha|\sup_s\operatorname{osc}_y U_3(s)\) and the phase-averaged pressure derivative suffices to exclude such an exact profile. The same inequality uses the actual weighted axial variance when it is available. The relevant angular-speed contribution is its product with the axial variation.

#### A fixed invariant weight for a periodic rotating profile

The time derivative of pressure can be removed by using the invariant density of the mean velocity. In a fixed rotating frame let \(U=M+v\), with \(M\) the phase average. Let \(w_M\) be the invariant probability density for drift \(-M-y/2+\alpha Jy\). Use \(\widetilde B=\Pi-\alpha C+2\alpha\Omega_3\) and write the shifted equation as

\[
 (\partial_s+L_M+v\cdot\nabla)\widetilde B
   =-|\Omega|^2+2\alpha\Omega\cdot\nabla U_3+\partial_sP,
 \qquad L_M=-\Delta+(M+y/2-\alpha Jy)\cdot\nabla .
\]

Average over one period and integrate against the fixed \(w_M\). The two time derivatives vanish, and invariance removes \(L_M\). Since \(v\) is solenoidal, the result, with overbars denoting the normalized phase average, is

\[
 \overline{\int |\Omega|^2 w_M}
 =-2\alpha\,\overline{\int (U_3-c(s))\Omega\cdot\nabla\log w_M\,w_M}
  +\overline{\int (\widetilde B-B_0)v\cdot\nabla\log w_M\,w_M}.
\]

Here \(c(s)\) is any spatially constant reference, and \(B_0(y)\) is any time-independent reference, because \(\overline v=0\). One choice is the phase mean of \(\widetilde B\). The absolute Fisher identity for \(w_M\) is still \(3/2\). The last term is bounded by the product of the weighted phase fluctuation of \(\widetilde B\) in \(L^2\) and the weighted \(L^2\) norm of \(v\cdot\nabla\log w_M\). The latter measures motion across the level sets of the mean invariant density. In an unrotated frame a nonzero exact periodic profile must have strictly positive correlation in this pairing. In particular, phase fluctuations entirely tangent to those level sets force zero, even with time-dependent pressure.

One can instead use the joint phase and axial average for \(M\). Its invariant density can be chosen axisymmetric, and a time-independent axisymmetric reference \(B_0\) is then subtracted by the joint zero mean of \(v\). In this case the correlation pairs only matching temporal and angular sectors, by orthogonality. Thus when \(\alpha=0\), disjoint joint Fourier supports of the Bernoulli fluctuation and the velocity across the density level sets exclude a nonzero exact profile. For bounded nonzero \(\alpha\), the axial-velocity term gives the additional contribution shown in the identity. This provides tests based on the mean diffusion and phase amplitudes, with no time derivatives of the pressure to evaluate.

#### The shifted identity at a variable dilation

Consider the continuation equation with drift \(g y\), reaction \(1-g\), and angular speed \(\alpha\) in the rotating frame. Put

\[
b_g=U+g y-\alpha Jy,\quad L_g=-\Delta+b_g\cdot\nabla,
\quad R=y\cdot U,\quad C=Jy\cdot U,\quad
\Pi_g=P+|U|^2/2+gR .
\]

For a smooth stationary solution of this rotating-frame equation, direct differentiation gives

\[
 L_g(\Pi_g-\alpha C)
 =- |\Omega|^2+2\alpha\Omega_3
   +(2g-1)(|U|^2+gR-\alpha C) .
\]

In the equation for \(gR\), differentiating the factor \(y\) adds \(g b_g\cdot U\). This cancels the rotation terms and leaves \((2g-1)gR\) and \(g|U|^2\). The energy square contributes \(-(1-g)|U|^2\). The angular momentum identity acquires \((2g-1)C\), and its pressure derivative cancels that of \(\Pi_g\). The remaining pressure Laplacian and gradient square give \(-|\Omega|^2\), as in the critical case.

Let \(w_g\) be an invariant density for \(-L_g\), let \(\mu_g=(g/(2\pi))^{3/2}e^{-g|y|^2/2}\), and put \(I=\int|\nabla\log(w_g/\mu_g)|^2w_g\). For \(g>0\) and bounded \(U\), the same invariant probability construction and Gaussian tail bound apply. The entropy and second-moment identities are

\[
 I=-g\int Rw_g=-\int U\cdot\nabla\log(w_g/\mu_g)w_g,
 \qquad \int |y|^2 w_g=3/g+I/g^2 .
\]

The rotation is skew against \(\mu_g\). In particular \(I\le K:=\int|U|^2 w_g\), and \(K-I=\int|U+\nabla\log(w_g/\mu_g)|^2w_g\). Integration of the shifted identity gives

\[
 \int |\Omega|^2w_g-2\alpha\int\Omega_3w_g
 =(2g-1)\left(K-I-\alpha\int Cw_g\right) .
\]

The cutoff integrations are valid for polynomial growth of the shifted quantity and its derivatives, because the invariant law has Gaussian tails. In particular when \(\alpha=0\) and \(0<g\le1/2\), its left side is nonnegative and its right side is nonpositive. Hence the vorticity is zero and every decaying steady velocity satisfying these hypotheses vanishes. For \(g>1/2\), any steady solution satisfies \(\int|\Omega|^2w_g\le(2g-1)K\).

For a family with a common decaying envelope \(M/(1+|y|)^{\beta_0}\), \(\beta_0>3/4\), and \((g,\alpha)\to(1/2,0)\), the displayed enstrophy tends to zero. Indeed \(|\int Cw_g|\le M\sqrt{3/g+M^2/g^2}\) and \(|\int\Omega_3w_g|\le(\int|\Omega|^2w_g)^{1/2}\). The kernel lower bound on each fixed ball holds uniformly for \(g\) in a compact positive range. If the velocities have the differentiated decay needed in the global enstrophy equation, a nonzero rotating solution has \(\|U\|_\infty^2\ge4-6g\) for \(g<2/3\). To see this, pair the vorticity equation with \(\Omega\), use skewness of rotation, and absorb the stretching by the bound \(\|U\|_\infty\|\Omega\|_2\|\nabla\Omega\|_2\). The common envelope places this nonzero velocity in a fixed ball. Local compactness follows, for example, from a uniform interior \(W^{1,4}\) bound. In the equation for \(\Delta U\), all first-order terms can be written as divergences of locally bounded coefficients plus bounded terms, and the canonical pressure is bounded in \(L^4\) by the quadratic stress through Riesz transforms. The interior elliptic estimate and Morrey's embedding then give a common local Hölder bound. A limiting velocity would be nonzero, curl-free and solenoidal with the same decay, which is impossible. Therefore a nonzero unforced branch with this common envelope cannot enter arbitrarily small neighborhoods of \((g,\alpha)=(1/2,0)\). This constrains continuation near the steady endpoint and leaves the intermediate angular speeds open. [Continuation family in Appendix C.3](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

### Changing the steady poloidal trace

At \(\omega=6\) and \(A=323.273286\), the localized-enstrophy trial has steady weighted free-inverse correction about \(770\) on the \(142\)-by-\(37\) spherical grid. A direct projected momentum fit reduced the steady \(L^2\) defect by about \(6.5\%\) but increased the sampled weighted inverse to \(823\). Its exact enstrophy root is \([29.36702,29.36703]\). A fit aimed at the weighted inverse instead keeps the original leading trace and gives \(715\) versus \(760\) on the fitting grid. The independent \(176\)-by-\(42\) grid gives a steady correction of \(733.27\) and a fundamental correction of \(9.34\) at squared length \(34.126683814993875\). [Weighted fit](rotation-order7-rigid-weighted-inverse-fit.json) · [Fitting program](rigid_weighted_steady_fit.py)

The pressure-free degree-two radial response of the localized-enstrophy trial is about \(-0.113\), while its own coefficient is about \(+0.625\). To change the leading trace, use the exactly solenoidal increment

\[
\gamma\operatorname{curl}\left(
\frac{\rho z}{1+r^2}\left(\frac{r^2}{1+r^2}\right)^7e_\phi
\right),\qquad
\gamma=-\frac{1012988139}{2000000000},\quad r^2=\rho^2+z^2 .
\]

The coefficient is a rational discretization of the smaller sampled root of the degree-two trace equation at the old length \(35.619905\). It reduces the weighted correction from \(756.64\) to \(504.45\) on the common \(124\)-by-\(27\) grid at that length. The rotating modes and exact divergence are preserved. A separate \(60\)-by-\(32\) enstrophy quadrature selects squared length \(29.4061483939\), and exact integration confines the enstrophy root to \([29.40614,29.40615]\). At the sampled length the \(176\)-by-\(42\) weighted inverse gives \(625.35\) in the steady component, with input envelope \(160.73\), and \(10.39\) in the fundamental, with input envelope \(5.19\). The absolute steady correction decreases, while its size relative to the trial's envelope increases. The sampled degree-two radial trace mismatch is \(-0.07838\). The degree-four radial mismatch has become the largest, about \(-0.6433\). [Trace updated checkpoint](rotation-order7-rigid-poloidal-trace-fit.json) · [Pressure-free trace](RadialProfileCertificate.md#a-pressure-free-poloidal-trace)

A second experiment keeps the same squared length and fits each of the poloidal and toroidal traces in degrees two, four and six. The six amplitudes of `steady_trace_directions((2,4,6),(8,),6)`, ordered by degree and then poloidal before toroidal, are the rational decimals \((-0.2170228289,-0.5539335740,-0.2578600209,-0.4865765172,0.3207743809,-0.5325540076)\). The fitting grid gives amplitude \(474.03757947009893\) from the sampled enstrophy balance and drops the joint six-trace mismatch from about \(0.795\) to \(1.21\times10^{-7}\) at its final floating point iterate. On replay at the stated amplitude with a \(200\)-by-\(50\) grid and degree cutoff 47, the independent degree-two stress trace mismatch is about \(-0.00125\). The steady weighted inverse rises to \(1371.62\), with input \(661.15\), and the fundamental rises to \(23.18\), with input \(7.63\). Higher steady degrees eight and ten also have substantial trace defects. The selected six traces alone gave poor guidance for reducing the full velocity defect. [Six-trace checkpoint](rotation-order7-rigid-six-trace-fit.json) · [Independent replay program](similarity_radial_inverse.py)

Exact spatial integration gives dimensionless renormalized energy divided by \(\pi^2\) in \([-0.022521,-0.022520]\) and \([-5.323206,-5.323205]\) for the one-trace and six-trace trials, respectively. The corresponding gradient squares divided by \(\pi^2\) are in \([1.532345,1.532346]\) and \([3.336289,3.336290]\). The one-trace spectrum exceeds its terminal shell level by a sampled factor \(4.02\) at dimensionless Fourier radius four. The six-trace spectrum stays below its terminal level at all nine sampled radii from \(0.05\) through \(12\). The exact negative renormalized energies fail the full energy identity at every positive length for each fixed shape. At the tested length and amplitudes these integrals give projected residual lower bounds in \(L^2_s\dot H^{-1}_x\) of \(598\) and \(14{,}869\), respectively. A spatially distant repair can alter the energy, with a separate cost in this norm. [Spectral shell diagnostics](spectral_shell_probe.py) · [Exact energy integration](phase_energy.py) · [Dual velocity bound](ProfileFourier.md#a-fourier-shell-must-exceed-the-terminal-trace-spectrum)

### Exact Gaussian core bounds

For \(t=(1+|x|^2)^{-1}\) and \(\mu=\lambda/8\), write the physical Gaussian factor as \(t f(t)\), with \(f(t)=e^{-\mu(1/t-1)}/t\) and \(f(0)=0\). Choose a rational polynomial \(p(t)\) from numerical Chebyshev interpolation. On a uniform rational grid, bound \(f-p\) by the alternating exponential series with range reduction and rational arithmetic. The bound extends from the grid to each cell with an additional \(h^2\sup|f''-p''|/8\) for grid spacing \(h\). The derivative of the polynomial is enclosed by its Bernstein coefficient range. For the exponential derivative, each \(t^{-k}e^{-\mu(1/t-1)}\) is bounded by \(\max(1,(k/\mu)^k)\) by maximizing in \(1/t\). These inequalities give a rigorous uniform error \(\delta\).

The weighted integral of the squared nonaxisymmetric velocity then lies between the two rational integrals with weights \(t(p(t)-\delta)\) and \(t(p(t)+\delta)\). All spatial integrations are the same angular and radial beta integrals as in the momentum verification. The factor \(t\) makes the comparison integrable even with a nonzero reciprocal-distance tail. For a length bracket \([a,b]\), the physical Gaussian norm \(G(\lambda)\) satisfies \((a/b)^{1/4}G(b)\le G(\lambda)\le(b/a)^{1/4}G(a)\). This follows from the decrease of the dimensionless Gaussian integral and the factor \(\sqrt\lambda\) in its physical squared norm. [Gaussian core verifier](gaussian_core_certificate.py)

The swirl-balanced checkpoint has core norm in \([0.830695,0.832791]\) at squared length \(52.99\). Thus its core norm is below \(0.834\) throughout \([52.99,53.01]\). The first core-constrained checkpoint has core norm in \([0.920941,0.931405]\) at squared length \(59.44\), so its norm is above \(0.920\) throughout \([59.42,59.44]\). The extended steady fit has core norm in \([1.057271,1.065002]\) at its fitted squared length \(51.8180859574\). These integral enclosures confirm the core increase independently of the fitting quadrature. Distant corrections can preserve strict core bounds because their contribution to the Gaussian integral tends uniformly to zero. [Swirl checkpoint](rotation-order7-rigid-enstrophy-swirl.json) · [Core-constrained checkpoint](rotation-order7-rigid-balanced-core-fit.json) · [Extended steady checkpoint](rotation-order7-rigid-balanced-extended-mean.json)

Selecting the co-rotating branch retains the same extremal vector potential in \((14,2)\) up to its common wave multiplier. Consequently the exact exposed-mode obstruction also applies to this steady rotating family whenever that potential is fixed and the support is unchanged. Its lowest-dimensional search must still allow higher harmonics or a change in the extremal wave.

### A steady swirl that lowers the enstrophy defect

For a steady axisymmetric swirl \(U\) with no meridional component, \(QU\) is purely azimuthal and \((\operatorname{curl}U)\times U\) is meridional. Thus the enstrophy defect \(E(V+cU)\) is exactly quadratic in \(c\). The quadratic coefficient is

\[
\frac\lambda4\|\operatorname{curl}U\|_2^2+\|QU\|_2^2+
A\bigl[\langle QV_0,(\operatorname{curl}U)\times U\rangle+
\langle QU,(\operatorname{curl}U)\times V_0+(\operatorname{curl}V_0)\times U\rangle\bigr],
\]

where \(V_0\) is the steady axisymmetric coefficient of \(V\). All terms involving other Fourier coefficients vanish by orthogonality. The azimuthal component of \(V_0\) also drops out of this expression. Minimizing the coefficient relative to the positive gradient-plus-Laplacian terms is a symmetric generalized eigenvalue problem in the swirl basis. At frequency \(16\), \(A=459\), and \(\lambda=53\), the lowest sampled ratio for the expanded profile is \(-1.1869\) on the \(24\)-by-\(10\) grid and \(-0.9961\) on the \(40\)-by-\(16\) grid. For the two-step modal profile the respective ratios are \(-1.1786\) and \(-0.9879\). The code selects a rational swirl from one eigenvector and can certify its quadratic coefficient by beta integration. An exact negative coefficient and a positive initial enstrophy defect would imply two real roots along this direction. The full projected momentum cost remains an independent test. [Steady swirl calculation](swirl_enstrophy_fit.py)

For the selected rational direction on the expanded profile, exact integration puts the quadratic coefficient divided by \(\pi^2\) in \([-8.236685,-8.236684]\times10^{-9}\) in the script's direction normalization. The smaller momentum cost among the two sampled roots is about \(87.07\) times the starting momentum norm. This direction gives a sign change of the sampled enstrophy defect at substantial momentum cost. [Distant repairs with an enstrophy bracket](ProfileTail.md#imposing-helicity-both-tail-equations-and-phase-energy-together)

The signs of the two exact integrals prove that this swirl direction has an enstrophy crossing at fixed \(\lambda=53\). The positive constant is at most \(1453.85079+53(30.83264)\) and the quadratic coefficient is negative. One exact root has magnitude at most \(613{,}000\): the average of the defects at the two opposite endpoints of that interval is strictly negative, regardless of the linear coefficient. The swirl preserves the leading trace and the nonzero fundamental mode in the core. The two-parameter correction therefore yields a nonzero smooth trial satisfying both averaged balances, both tail equations and the phase-energy identity. This establishes feasibility of those identities for the rational seed, while the momentum equation still requires an exact zero.

An alternative direction gives priority to the linearized momentum cost. On the steady swirl basis, the exact sampled defect has the form \(e_0+2b^\top x+x^\top Hx\). Use the Gram matrix \(G\) of the pressure-projected momentum derivative, with a small positive diagonal regularization, to measure \(x^\top Gx\). In orthonormal coordinates for \(G\), write \(D\) for the resulting symmetric enstrophy quadratic form. The stationary coefficients for the minimum-cost crossing have the form \(-\mu(I+\mu D)^{-1}b\), with \(\mu\ge0\) restricted by \(I+\mu D\succeq0\). The defect decreases on this interval. At a singular endpoint, add a component in the least-eigenvalue eigenspace to enforce balance. Completing the square in the penalized objective proves the minimum for the exact sampled quadratic model. The computation rounds the direction to rationals and separately tests both roots against the full sampled momentum residual, including the swirl's quadratic self-convection.

On the enstrophy-adjoint checkpoint, the \(32\)-by-\(12\) grid gives a best sampled momentum ratio of \(48.87\) for this weighted direction at \(A=459,\lambda=53,\omega=16\). The negative quadratic coefficient is also exact. Its interval divided by \(\pi^2\) is \([-5.61,-5.60]\times10^{-10}\), and it reaches zero for this direction at \(\lambda\in[122.35010,122.35011]\). The weighted search uses a different background checkpoint from the \(87.07\) experiment. [Momentum-weighted swirl calculation](swirl_enstrophy_fit.py)

## A constraint on exposed Fourier modes

Consider a smooth decaying exact profile with finite support in the cylindrical azimuthal and time variables. Let \(k=(m,n)\) be a nonzero index in the support that uniquely maximizes a real linear functional of the indices, with positive maximum. The coefficient at \(2k\) has no contribution from the free equation. The only nonlinear term there is the self-convection of the coefficient at \(k\), so it must be a gradient by the pressure equation.

An exposed coefficient of this kind cannot have zero axial velocity. If it did, write its horizontal meridional components as \(v_r=im\psi/r\) and \(v_\theta=-\partial_r\psi\) when \(m\ne0\), using incompressibility. Its self-convection has zero axial component, so the \(2k\) pressure is independent of \(z\). The horizontal convection must then vanish too, since it tends to zero as \(|z|\to\infty\) at fixed \(r\). Its radial component is

\[
\frac{m^2\psi^2-r^2(\partial_r\psi)^2}{r^3},
\]

with ordinary complex squares. On each interval in \(r>0\) where \(\psi\ne0\), its vanishing gives \(\partial_r\psi/\psi=\pm m/r\), with the sign fixed by continuity. The resulting power \(c r^{\pm m}\) cannot end at a finite nonzero radius where \(\psi=0\). Smoothness at the axis and radial decay force \(c=0\) for either power. If \(m=0\), incompressibility and smoothness give \(v_r=0\), and the radial self-convection is \(-v_\theta^2/r\), which again forces zero. This test applies to an exact finite-mode ansatz that exposes a horizontal mode. Adding modes can move that mode into the interior of the support and add other interactions at \(2k\).

#### Exact cancellation among waves of one sign

For an exposed mode with \(m\ne0\), neither of the other cylindrical components can vanish identically either. To see this for zero azimuthal component, write the radial and vertical components as \(a,c\). The azimuthal component of their self-convection is zero, so the scalar gradient coefficient at \(2m\) must vanish. Thus \((a\partial_r+c\partial_z)a=(a\partial_r+c\partial_z)c=0\). On an open patch with \(a\ne0\), put \(q=c/a\). Incompressibility gives \(\partial_z q=-1/r\) and the two convection equations give \((\partial_r+q\partial_z)q=0\). Substituting \(q=-z/r+d(r)\) yields \(2z/r^2+d'(r)-d(r)/r=0\) throughout the patch, which is impossible. Hence \(a=0\) and incompressibility and vertical decay give \(c=0\). If instead the radial component is zero, write the azimuthal and vertical components as \(b,c\). Then \(im b/r+\partial_zc=0\), so the vertical component of self-convection is zero. The pressure coefficient at \(2m\) is independent of \(z\), and its azimuthal derivative tends to zero as \(|z|\to\infty\) at fixed \(r\). This makes the pressure coefficient zero. The radial self-convection is \(-b^2/r\), so \(b=0\), and then \(c=0\).

There are nevertheless nonzero smooth decaying exposed-wave coefficients with all three components present and identically zero self-convection. Let \(q=x_1+i x_2\), \(r=|q|\), \(z=x_3\), and choose \(b_0,c_0>0\). Set

\[
h=(1,i,i c_0 q),\qquad
F=z-i(b_0+c_0r^2/2),\qquad D=h\cdot\nabla .
\]

Directly, \(Dq=DF=0\), \(Dh=0\) and \(\nabla\cdot h=0\). For any positive integer \(m\) and holomorphic function \(f_m\) on a neighborhood of the range of \(F\), the field

\[
W_m=q^{m-1}f_m(F)h
\]

is solenoidal. In cylindrical components it is a coefficient of \(e^{im\phi}\). More strongly, \((W_m\cdot\nabla)W_n=0\) for every pair built with the same \(b_0,c_0\). This follows by differentiating both scalar factors and \(h\) along \(D\). The conjugate waves have the same property with each other. For rigid temporal factors \(e^{ij\omega s}\) on azimuths \(m=j m_0\), mixed products of positive and negative waves have difference indices. The angular support \(0,\pm m_0,\ldots,\pm N m_0\) is consequently closed under convection for an axisymmetric mean and these waves, regardless of amplitude. Pressure projection and the free operator also preserve that support. The lower equations may take the coefficients outside this wave family.

The construction includes rapidly decaying waves. For \(f_m(F)=F^{-p}\) with integer \(p\ge m/2+2\), the velocity and its first two derivatives obey the pointwise profile envelopes since \(|F|\gtrsim 1+r^2+|z|\). It also includes Schwartz waves by taking

\[
f_m(w)=\int_1^2 \eta_m(k)e^{-ikw}\,dk,
\qquad \eta_m\in C_c^\infty((1,2)).
\]

There is Gaussian decay in \(r\), and integration by parts in \(k\) gives arbitrary inverse powers in \(z\), also after differentiation. For example any nonnegative nonzero \(\eta_m\) makes the scalar nonzero at \(z=0\), since the integrand then has one sign.

For a single wave let \(E(r,z)=r^{2m-2}|f_m(F)|^2\). The exact mean convection of \(W_m+\overline{W_m}\), in cylindrical components, is

\[
(2\partial_r E,\ 2c_0r\partial_z E,\ 2c_0^2r^2\partial_z E).
\]

In fact \(\overline Dq=2\), \(\overline DF=-2ic_0\overline q\) and \(\overline Dh=2ic_0e_z\). At azimuth zero put \(A=q^{m-1}f_m(F)\) and \(C=\overline A(\partial_q A-ic_0r\partial_F A)\), with the partials treating \(q,F\) as separate complex variables. The two mixed terms sum to \(4\operatorname{Re}(Ch+ic_0E e_z)\). Now \(2\operatorname{Re}C=\partial_r E\) and \(\operatorname{Im}C=-(c_0r/2)\partial_z E\). Subtracting \(2\nabla E\) gives a pressure-free source representative with components \((0,2c_0r\partial_z E,2(c_0^2r^2-1)\partial_z E)\). In particular a single axial plane wave \(f_m(w)=e^{-ikw}\) has only a mean gradient and provides no projected mean forcing. Axial amplitude variation is necessary for this one-wave source.

If all spectral weights \(\eta_m\) are real, the co-rotating wave sum is invariant under the half-turn about the \(x_1\)-axis, since \(F(r,-z)=-\overline{F(r,z)}\) and \(f_m(-\overline w)=\overline{f_m(w)}\). An exact nonaxisymmetric rigid profile at nonzero angular speed cannot have this symmetry as a full vector field. The half-turn reverses the rotation generator, so subtracting the transformed momentum equation makes that generator applied to \(V\) a spatial gradient. It is solenoidal and decays, so it vanishes. A search in the wave family must allow a full profile that breaks the half-turn, for instance through complex spectral weights or through the mean.

The simple algebraically decaying family cannot itself solve the remaining equations with an axisymmetric mean obeying the pointwise derivative envelopes. On a cone separated from the axis, a nonzero \(F^{-p}\) wave has leading axial component of degree \(d=m-2p<-1\), leading radial vorticity of degree \(d-1\) and nonzero angular frequency. Pick a nonzero wave of maximal \(d\). In its vorticity equation the drift and time derivative multiply the leading coefficient by \((d+1)/2+ij\omega\), which is nonzero. Viscosity and interactions with the mean are two powers smaller, and all other interactions contributing to that azimuth decay faster as well. Thus the leading term cannot cancel.

#### The compact vertical frequency version cannot close the lower equations

The Schwartz wave family above has a separate obstruction. This holds also for spectral weights smooth on \(\mathbb R\) and supported in \([0,K]\) for a fixed finite \(K\), including weights whose supports touch zero. Suppose there are finitely many such waves and their conjugates, together with an axisymmetric mean, and the full profile obeys the pointwise velocity and first two derivative envelopes. Take the Fourier transform in \(z\) with inverse factor \(e^{-ikz}\). For the positive azimuth \(m\), write

\[
A=r^{m-1}\eta_m(k)e^{-k(b_0+c_0r^2/2)},\qquad s_k=c_0kr^2.
\]

The complex cylindrical velocity coefficient is \((A,iA,ic_0rA)\). Its vorticity coefficient is \(A P_m\), where

\[
P_m=(-mc_0-k,\ -i(mc_0+k-c_0s_k),\ -ic_0kr).
\]

For \(r\ge1\), uniformly in \(k\in[0,K]\), one has \(|P_m|\asymp 1+s_k\) and \(|r\partial_rP_m|+|r^2\partial_r^2P_m|\le C|P_m|\). For the lower bound use the first component when \(s_k\) is bounded and the second when it is large. The identities \(r\partial_r A=(m-1-s_k)A\) and \(r\partial_r s_k=2s_k\) give

\[
(\partial_r^2+r^{-1}\partial_r)(AP_m)=r^{-2}s_k^2 AP_m+E_m,
\qquad |E_m|\le C r^{-2}(1+s_k)|AP_m|.
\]

Let \(Y(r)\) be the squared \(L^2(dz\,d\phi)\) norm of the full nonaxisymmetric vorticity at radius \(r\), and let \(J(r)\) be the same Fourier squared norm with an extra factor \(s_k\) on positive modes and its conjugate counterpart on negative modes. Radial dilation has real pairing at most \(CY-J/2\), and the radial Laplacian with its negative sign has real pairing bounded above by \(CY\), using the nonpositive leading square and \(s_k/r^2\le c_0K\). The other linear terms are bounded above by \(CY\) too. Vertical viscosity uses \(|k|\le K\), vertical dilation integrates to \(-Y/4\), the rotation term is skew, and the angular part of the vector Laplacian has matrix coefficients of order \(r^{-2}\) on this finite support.

The nonaxisymmetric vorticity equation has no contribution from a product of two mean terms. The displayed coefficients give the fixed-radius bounds

\[
\|V'\|_2\le Cr\sqrt Y,\qquad
\|\nabla V'\|_2\le C\sqrt Y,\qquad
\|\nabla\Omega'\|_2\le Cr\sqrt Y ,
\]

where primes denote the nonaxisymmetric parts. For the derivative of the axial velocity use \(|s_k A|\lesssim|AP_m|\), and for the vorticity radial derivative use \(s_k/r\le c_0Kr\). The pointwise envelope bounds \(V,\nabla V,\nabla\Omega\) by \(C/r,C/r^2,C/r^3\) at these radii. Expanding the transport and stretching terms with at least one primed factor and applying Cauchy–Schwarz therefore bounds their real pairing with \(\Omega'\) by \(CY\). An exact vorticity equation would imply \(J\le C Y\).

Differentiating \(Y\) now gives \(rY'\ge-2J-CY\ge-C'Y\). If any wave is nonzero then \(Y(r)>0\) at each \(r>0\) because the first component of its Fourier vorticity is never zero on its nonzero spectral weight. Integration yields a polynomial lower bound for \(Y\) as \(r\to\infty\). But each smooth spectral weight supported in \([0,K]\) is flat at zero. Bounding \(|\eta_m(k)|\le C_N k^N\) in the Fourier integral above makes \(Y(r)\) decay faster than every inverse power. This contradiction excludes the compact vertical frequency family as an exact finite rotating ansatz. Its exact same-sign cancellation can still be used for trial fields on a core if the low equations are allowed to change their wave form.

The core use can preserve an independently specified terminal trace. Take finitely many Schwartz waves in the cancellative family. To each nonzero angular mode add the curl of a smooth cutoff times a vector potential for an admissible leading tail of that mode. The cutoff is zero for \(|y|\le R\) and one for \(|y|\ge2R\). A potential of size \(O(1)\) with derivative bounds \(O(|y|^{-j})\) is obtained from the radial and axial velocity components by multiplying them by the cylindrical radius and dividing by \(im\), using the zero azimuthal potential gauge. The added velocities are solenoidal and have size \(O(|y|^{-1-j})\) at derivative order \(j\) on their support. Their homogeneous first Sobolev norm is \(O(R^{-1/2})\).

With an arbitrary axisymmetric mean in the class, momentum coefficients beyond the retained angular support come only from convection. Those coefficients vanish inside \(B_R\) and are bounded pointwise by \(C|y|^{-3}\) outside it. Thus their total projected raw residual is \(O(R^{-3/2})\), and the same estimate bounds their response in the homogeneous first Sobolev norm by the free inverse. The full linear residual of the leading-tail cutoff belongs entirely to the retained modes and can have a larger raw norm because of its drift. Its free response is the cutoff velocity itself, of size \(O(R^{-1/2})\) in that norm. This separates the high-harmonic cancellation in the core from the leading-tail requirement. The retained momentum equations still need to be solved. [Free inverse estimate](RadialProfileCertificate.md#a-nonlinear-residual-and-a-period-test)

Packed integer products were benchmarked on the dense checkpoint polynomials. Python packing was slower than sparse multiplication. Local GMP improved the sampled product timings by only \(1.09\)–\(1.28\) times before any integration. Rounding the core at the vector-potential level while preserving both tails also left the dominant common denominators unchanged on the current candidates. Exact verification keeps the sparse rational convolution and accelerates the norm integration by keeping each polynomial's common coefficient denominator outside its integer square. For exponents in \(\tfrac12\mathbb Z\), combine weighted integer coefficients over common beta denominators, then apply the integer and half-integer radial anchors separately. This gives the same integral. It took less than half the elapsed time in a local benchmark on two dense fundamental-vorticity examples. [Checkpoint verifier](verify_profile_checkpoint.py)

The exact Fourier expansion now accumulates every interaction of one output coefficient over a common rational denominator. Each complex vector is converted to integer coefficients once per interaction. The cross products and the linear contribution are summed as integers before converting the output back to rationals. The coupled coefficients agree exactly with the previous construction on manufactured profiles at both frequencies. In a dense \((19,1)\) residual from the saved two-step selection, the elapsed time fell from \(12.50\) to \(5.74\) seconds and all rational coefficients agreed.

The sampled fit can also use the system Accelerate BLAS to accumulate basis columns in double precision, with the same cached monomials. In the two-step selection at frequency \(16\), a complete sampled residual took \(5.16\) seconds through this path compared with \(8.45\) seconds through the Python path. The maximum relative squared difference across Fourier pairs was below \(5\times10^{-19}\) with the denominator augmented by one. This option affects only sampled evaluations used to choose trial coefficients and pressures. Final residual integrals still use rational arithmetic.

### Azimuthal stress required to sustain a rotating profile

Let \(U\) be a smooth rigidly rotating unit-viscosity profile at dilation \(g>0\), in the convention of the shifted Bernoulli equation above. Write \(M\) for the azimuthal average taken in the rotating cylindrical frame, \(v=U-M\), and \(T=\overline{v\otimes v}\) for the Reynolds stress. Assume the differentiated decay of the preceding section, with \(\beta_0>3/4\). The following tests concern the exact unforced equation. They retain the dependence on the wave through \(T\) and have no explicit dependence on rotational speed.

The mean is solenoidal. Equivariance under rotation commutes with diffusion, dilation and gradient, and kills the rotation generator under averaging. The two cross terms of the averaged stress vanish. Consequently \(M\) satisfies the stationary similarity equation with canonical mean pressure and effective force \(F=-\operatorname{div}T\). Its swirl \(\Gamma=r M_\theta\) satisfies

\[
 -\Gamma_{rr}+r^{-1}\Gamma_r-\Gamma_{zz}
 +(M_r+g r)\Gamma_r+(M_z+g z)\Gamma_z+(1-2g)\Gamma
 = -r(\operatorname{div}T)_\theta.
\tag{S1}
\]

Indeed the azimuthal component of the divergence of an axisymmetric symmetric stress is \(\partial_r T_{r\theta}+2T_{r\theta}/r+\partial_z T_{z\theta}\), and its pressure derivative vanishes. Multiplication of the cylindrical azimuthal velocity equation by \(r\) gives the transport in (S1). [Axisymmetric swirl equation, Section 5](https://doi.org/10.1007/s40818-023-00156-7)

There is an explicit pointwise stress bound for \(0<g\le1/2\) that requires no smallness of the meridional strain. Choose \(a(r)\le\inf_z M_r(r,z)\), bounded at infinity and \(O(r)\) at zero, and choose \(q(r)\ge \sup_z r|(\operatorname{div}T)_\theta(r,z)|\), nonnegative, \(O(r^2)\) at zero and decaying at infinity. Such envelopes follow from the smoothness at the axis and the differentiated decay. Set

\[
 m(r)=r^{-1}\exp\left(-g r^2/2-\int_0^r a(s)\,ds\right),\qquad
 H_q(r)=\int_0^r \frac{1}{m(t)}\int_t^\infty m(s)q(s)\,ds\,dt .
\]

Then \(|\Gamma(r,z)|\le H_q(r)\) for all \(r,z\). In fact \(H_q\) is increasing and solves \(-H_q''+(1/r+g r+a)H_q'=q\), so the left operator of (S1) on \(H_q\) is at least \(q\). To compare on an unbounded cylinder, construct \(H_1\) by the same integral with \(q=1\). Near zero it is \(O(r^2(1+|\log r|))\); at infinity \(H_1'(r)\) is comparable to \(1/r\) by the boundedness of \(a\), so \(H_1\to\infty\). Compare \(\pm\Gamma\) with \(H_q+\varepsilon(1+H_1)\). At \(r=R\) the comparison holds for \(R\) large if \(\Gamma\) is bounded, as in the critical reciprocal-distance class. For a weaker decaying envelope, replace \(H_1\) in the barrier by \(H_{1+r^k}\) with \(k>1\). Its growth at infinity is comparable to \(r^k\), by the same integral and boundedness of \(a\), and \(\Gamma=O(r)\) uniformly in \(z\). At \(r=\delta\) it holds for small \(\delta>0\) by the uniform axial bound \(\Gamma=O(r^2)\). On the end faces \(z=\pm Z\) it holds when \(Z\) is large for fixed \(R\), by spatial decay. The scalar maximum principle on the resulting rectangle applies since \(1-2g\ge0\). Let \(\varepsilon\) decrease to zero. This gives a direct integral screen for steady-swirl trials from their nonaxisymmetric stress.

For an integrated version, write \(h=\Gamma/r^2\) and lift \((r,z)\) to \(Y=(X,z)\in\mathbb R^4\times\mathbb R\), with \(r=|X|\). Define \(B=(M_r X/r,M_z)\), \(K=(T_{r\theta}X/r,T_{z\theta})/r\), and let \(\gamma_5\) be the normalized Gaussian of covariance \(g^{-1}I\). Multiplying out (S1) gives

\[
 -\Delta_5 h+(gY+B)\cdot\nabla_5 h+(1+2M_r/r)h=-\operatorname{div}_5 K .
\]

This identity follows from \(\Delta_5 h=h_{rr}+3h_r/r+h_{zz}\). It can be tested away from the axis and the cutoff removed. Smooth axial averages have \(M_\theta=O(r)\), \(T_{r\theta}=O(r^2)\), and \(T_{z\theta}=O(r)\) by rotational invariance and smoothness of the underlying average. In particular the resulting terms are locally integrable against the lifted volume and the axial boundary terms vanish. Since \(\operatorname{div}_5 B=2M_r/r\), the Gaussian identity is

\[
 \int \bigl(|\nabla_5 h|^2+V h^2\bigr)\,d\gamma_5
 =\int K\cdot(\nabla_5h-gYh)\,d\gamma_5,
 \qquad V=1+\frac{M_r}{r}+\frac g2(rM_r+zM_z).
\tag{S2}
\]

The adjoint gradient norm on the right satisfies \(\int|\nabla_5 h-g Yh|^2\,d\gamma_5=\int(|\nabla_5h|^2+5g h^2)\,d\gamma_5\) by Gaussian integration by parts. If \(V\ge\delta>0\), (S2) yields

\[
 \left(\int |\nabla_5h|^2+\delta h^2\,d\gamma_5\right)^{1/2}
 \le \sqrt{\max\{1,5g/\delta\}}\,\|K\|_{L^2(\gamma_5)} .
\]

A separate necessary identity controls the whole mean vorticity, including its meridional contribution. Let \(w\) be the invariant probability of \(\Delta-(M+g y)\cdot\nabla\), \(b=M+g y\), \(\mu_g\) the three-dimensional Gaussian of covariance \(g^{-1}I\), and \(a_0=b+\nabla\log w=M+\nabla\log(w/\mu_g)\). Then \(\operatorname{div}(w a_0)=0\). Pressure for the mean-with-stress equation satisfies \(\Delta P=-\partial_i M_j\partial_j M_i+\operatorname{div}F\). The forced version of the preceding shifted Bernoulli computation therefore adds \(b\cdot F-\operatorname{div}F\) to its right side. Invariant averaging gives

\[
 \int|\operatorname{curl}M|^2 w
 =(2g-1)\int |a_0|^2w+\int F\cdot a_0\,w .
\tag{S3}
\]

Here the steady Fisher identity above gives \(\int |a_0|^2w=\int |M|^2w-I\). As a consequence at \(0<g\le1/2\),

\[
 \int|\operatorname{curl}M|^2w
 \le\|\operatorname{div}T\|_{L^2(w)}\|a_0\|_{L^2(w)}
 \le\|\operatorname{div}T\|_{L^2(w)}\|M\|_{L^2(w)} .
\]

These identities constrain the amount and sign of the stress that must support the axisymmetric mean. They allow large mean strain and large wave stress, both of which need further control to exclude a rotating profile.

#### A bound on the frequency of an exact rigid profile

Fix \(g=1/2\). Within a fixed differentiated reciprocal-distance envelope, a nonzero exact unforced rigid profile with cyclic order \(N\) cannot have arbitrarily large fundamental frequency \(N|\alpha|\). The constants below depend on the envelope size, and are uniform in the rotational speed and cyclic order.

To get bounds independent of \(\alpha\), regard the profile as an exact whole-space solution on negative physical times by undoing similarity scaling and rotating the spatial and vector coordinates together. Its \(L^\infty\) bound on each closed negative-time slab depends only on the profile velocity bound. Bounded mild smoothing on a fixed slab ending at physical time \(-1\) gives uniform global bounds on \(\nabla U\) and \(\nabla^2 U\). The classical bounded solution agrees with the mild solution on this slab by the projected heat formula, using the canonical stress pressure and spatial decay to exclude harmonic gradients. To bound \(\nabla P\), split the differentiated double Riesz integral into distances below and above one. In the near term use the subtraction for the degree \(-3\) kernel on the differentiated stress, whose Lipschitz bound follows from the two velocity derivative bounds. In the far term move the derivative to the kernel, which is then integrable, and use the bounded stress. These bounds apply even though the physical time derivative may contain a rotation term. [Bounded-data analytic smoothing](https://doi.org/10.3934/dcds.2010.27.231)

For \(R_\phi=\exp(\phi J)\), differentiation of \(R_{-\phi}U(R_\phi y)\) introduces \(\mathcal A U=(Jy)\cdot\nabla U-JU\). The profile equation and the preceding uniform bounds give \(|\alpha\mathcal A U(y)|\le C(1+|y|)\). The orbit has period \(2\pi/N\). Its value differs from its average by at most \(\pi/(2N)\) times the supremum of its derivative, by averaging the shorter distance to zero on the period. It follows that

\[
 |v(y)|\le\frac{C(1+|y|)}{N|\alpha|},\qquad
 |\operatorname{div}T(y)|\le\frac{C(1+|y|)}{N|\alpha|}.
\]

The second inequality uses the uniformly bounded first derivatives of \(v\) and differentiation of the tensor average. The invariant density for the mean drift in (S3) has a uniform second moment and a uniform positive lower bound on every fixed ball. Thus (S3) at \(g=1/2\) implies

\[
 \int_{B_R}|\operatorname{curl} M|^2\le \frac{C_R}{N|\alpha|}
\]

for each fixed \(R\). If a sequence of nonzero profiles with the common envelope had \(N|\alpha|\to\infty\), their means would have a locally uniformly convergent subsequence by the uniform derivative bound. The limit is curl-free and solenoidal. Each component is an entire harmonic function and tends to zero at infinity by the common envelope. The limit is therefore zero, and the uniform orbit bound makes the full profiles converge locally to zero as well. By common decay this convergence is uniform globally. It contradicts \(\|U\|_\infty^2\ge4-6g=1\), from the unweighted vorticity pairing above. This excludes the large-frequency endpoint even along sequences whose angular speeds remain bounded and whose cyclic orders increase. Together with the small-speed exclusion it leaves a bounded frequency range for fixed-envelope rigid profiles. The argument concerns rigid rotation, while the published counter-rotating construction is genuinely time-periodic in every single rotating frame.

#### A lower period bound for general discretely self-similar profiles

Chae and Wolf proved a lower period bound under a common reciprocal-distance envelope. Pineau and Vicol recover that result and treat several regimes of rotation. The mean-stress argument below recovers the envelope result and leads to a variant under a uniform distribution-function bound. [Chae–Wolf, Theorem 1.3](https://arxiv.org/pdf/1610.09464) · [Pineau–Vicol, Theorems 1.4 and 1.6](https://arxiv.org/html/2607.09619v2#S1)

The same mean-stress proof also applies to a genuinely time-periodic similarity profile \(W(s,y)\) at \(g=1/2\), including one with counter-rotating components. Assume smoothness, the common spatial envelope \(|W(s,y)|\le M_0/(1+|y|)\), and differentiated decay ensuring the global vorticity pairing. Write \(S\) for its period, \(M(y)=S^{-1}\int_0^S W(s,y)\,ds\), \(v=W-M\), and \(T=S^{-1}\int_0^S v\otimes v\,ds\). Time averaging kills \(\partial_s W\) and commutes with the other linear terms, so the mean again solves the stationary equation with \(F=-\operatorname{div}T\). Identity (S3) used solely this mean equation and therefore holds for this time average. The cylindrical swirl test is needed only when the mean is axisymmetric.

Undo the physical similarity transformation on a fixed relative time slab ending at the desired phase. The common velocity envelope gives a uniform bounded-data estimate on the spatial derivatives up through third order, independently of \(S\) and the phase. The pressure kernel split gives corresponding bounds for \(\nabla P\) and \(\nabla^2P\). For the second pressure derivative, localize the undifferentiated stress convolution at unit distance, place both derivatives on the stress in the near part and both on the kernel in the far part. The local subtraction is controlled by the third stress derivatives and the far kernel is integrable. The similarity equation and its first spatial derivative now give

\[
 |\partial_s W(s,y)|+|\nabla\partial_s W(s,y)|\le C(M_0)(1+|y|).
\]

On the time circle the mean of the shorter distance to a given phase is \(S/4\). Hence \(|v|+|\nabla v|\le C(M_0)S(1+|y|)\) and \(|\operatorname{div}T|\le C(M_0)S^2(1+|y|)^2\). The invariant law of \(\Delta-(M+y/2)\cdot\nabla\) has uniformly bounded fourth moment and its local density lower bound is uniform under the same envelope. The moment bound follows from the generator on \(1+|y|^4\), whose leading term is \(-2|y|^4\), with lower-degree terms controlled by the bounded mean velocity. Equation (S3) gives

\[
 \int_{B_R}|\operatorname{curl}M|^2\le C(M_0,R)S^2.
\tag{S4}
\]

For a nonzero periodic profile the integrated, unweighted vorticity equation gives \(\sup_{s,y}|W(s,y)|\ge1\). In detail, its integrated stretching is at most \(\sup|W|\,\|\Omega\|_{L^2_{s,y}}\|\nabla\Omega\|_{L^2_{s,y}}\), where the norms integrate over one period. Periodicity cancels the temporal boundary, and diffusion and the free dilation contribute \(\|\nabla\Omega\|_{L^2_{s,y}}^2+\|\Omega\|_{L^2_{s,y}}^2/4\). The arithmetic-geometric mean inequality proves the claimed threshold. If nonzero profiles with the common envelope had \(S\downarrow0\), the means would converge locally along a subsequence to a decaying curl-free solenoidal field by (S4), hence to zero. The orbit estimate gives local convergence of the full profiles to zero uniformly in their phases, and the spatial envelope extends this convergence globally. This contradicts the threshold. Thus there is a strictly positive lower bound on the period for each fixed envelope size. This supplies no numerical exclusion at the period near \(0.36\) used in the authors' conditional construction.

The compactness argument in (S4) can be replaced by a numerical inequality once bounds for the local invariant density and uniform derivative estimates are given. Take \(R\ge4\max(1,M_0)\), so that \(|M|\le1/4\) outside \(B_R\). If \(C(M_0)S(1+R)\le1/4\), there is a point of \(B_R\) where \(|M|\ge3/4\). Write \(Z=\operatorname{curl}M\) and set \(V_0=\operatorname{curl}(-\Delta)^{-1}(\mathbf{1}_{B_{2R}}Z)\). On \(B_{2R}\) the vector \(M-V_0\) is harmonic. The gradient of the Newton kernel has absolute integral at most \(4R\) over the translated source ball, since it is bounded by its integral over \(B_{4R}\). The harmonic maximum principle and the bound for \(M\) on \(\partial B_{2R}\) then give

\[
 \sup_{B_R}|M|\le 1/4+8R\sup_{B_{2R}}|Z|.
\]

Thus \(\sup_{B_{2R}}|Z|\ge1/(16R)\). If \(L\) bounds \(\|\nabla Z\|_\infty\), take \(d=\min(1,1/(64R\max(1,L)))\). There is a ball of radius \(d\) in \(B_{2R+1}\) on which \(|Z|\ge1/(64R)\), by starting at a point where \(|Z|>1/(32R)\). Substitution in (S4) gives the explicit necessary inequality

\[
 C(M_0,2R+1)S^2\ge \frac{4\pi d^3}{3(64R)^2}.
\]

The same obstruction is stable near the critical dilation. For \(g\) in a fixed compact positive range below \(2/3\), the generalized profile equation comes from a negative-time equation with viscosity \(\nu(t)=(-t)^{2g-1}\) under \(t=-e^{-s}\) and \(u(t,x)=e^{(1-g)s}W(s,e^{gs}x)\). On the fixed physical slab used for derivative estimates, \(\nu\) is uniformly bounded above and below. Changing time by its integral restores the heat propagator, with a bounded scalar coefficient on convection. The bounded-data derivative estimates are uniform on this parameter range. The orbit and stress bounds remain uniform, and (S3) bounds the local mean vorticity square by \(C_R((2g-1)_++S^2)\). The phase-averaged unweighted vorticity equation gives \(\sup|W|^2\ge4-6g\), uniformly positive near \(1/2\). The same argument therefore excludes a joint limit \(S\to0\) and \((g-1/2)_+\to0\) for nonzero exact unforced profiles with a common envelope.

### A rationally weighted swirl constraint on a fitted shape

In the dimensionless radius variable \(x=y/\sqrt\lambda\), write the physical profile as \((A/\sqrt\lambda)U(x)\). For this calculation let \(M\), \(f=M_\theta\) and \(T\) be the dimensionless mean, swirl velocity, and Reynolds stress before multiplying by the amplitude. Put \(t=(1+|x|^2)^{-1}\) and \(\chi=t^3\). Pair the azimuthal mean velocity equation with \(\chi f\); integrate in three-dimensional volume. There is no mean azimuthal pressure gradient. The axis and far-field boundary terms vanish by smoothness and decay. After removing the factor \(A^2/\sqrt\lambda\), the necessary identity becomes

\[
 D_\chi+\lambda R_\chi+A(C_\chi-Q_\chi)=0,
\]

where all the integrals below are dimensionless,

\[
\begin{aligned}
 D_\chi&=\int \bigl[\chi(|\nabla f|^2+f^2/r^2)+(-15t^4+24t^5)f^2\bigr],\\
 R_\chi&=\int \bigl[(1+g/2)t^3-3g t^4\bigr]f^2,\\
 C_\chi&=\int\left[\chi M_r/r+3t^4(rM_r+zM_z)\right]f^2,\\
 Q_\chi&=\int \left[T_{r\theta}\left(\partial_r(\chi f)-\chi f/r\right)
               +T_{z\theta}\partial_z(\chi f)\right].
\end{aligned}
\]

Here \(-\Delta\chi/2=-15t^4+24t^5\), and the weighted free dilation and reaction coefficient is \((1-5g/2)\chi-(g/2)x\cdot\nabla\chi\). The subtraction in the stress test comes from the angular derivative of the unit vector \(e_\theta\). The factors of \(\lambda\) follow from the two spatial derivatives in diffusion, zero net derivative scale in free dilation and reaction, and the three factors of velocity with one derivative in the nonlinear terms. At \(g=1/2\) the free form on the left is strictly positive for nonzero \(f\) and \(15\le\lambda<36\). With \(s=|y|^2\), the sign of its physical coefficient, after multiplying by the positive denominator and removing the positive normalization of \(\chi\), is the sign of

\[
 (5/4)s^2+(\lambda-15)s+9\lambda-\lambda^2/4.
\]

This reduces the mean swirl equation to an independent affine constraint on \((\lambda,A)\) for any fixed rational shape. The coefficients can be enclosed by the same beta integrals as the unweighted energy and enstrophy tests. In the rigid branch the zero azimuthal frequency of each wave stress pairs a retained wave with its conjugate, so the radial phases cancel and the stress is rational in the same basis.

A sampled fit in the steady directions imposed both global scalar balances at \(\lambda=29.4061483939\) and \(A=373.637285247\), with \(\omega=6\). It leaves the leading trace and both nonaxisymmetric waves unchanged. The fine independent \(194\)-by-\(48\) replay gives steady free-inverse defect \(624.34\), close to \(625.35\) for the previous rigid fit. The fundamental and second-harmonic scores are \(14.23\) and \(0.3063\); the fundamental worsens from about \(10.39\). The displayed version of (S2), with the normalized five-dimensional Gaussian, requires amplitude about \(779.47\) for this shape and fixed length according to both the \(100\)-by-\(26\) and \(175\)-by-\(40\) quadratures. At the sampled global balance amplitude its signed defect in (S2) is about \(54.38\). The prior rigid shape requires amplitude about \(1573.69\) under the same Gaussian constraint. These are sampled residual diagnostics. [Energy and enstrophy fit](rotation-order7-rigid-energy-enstrophy-fit.json)

Exact beta-integral evaluation on the saved shape at \(\lambda=29.4061483939\) gives, after dividing all coefficients by \(\pi^2\),

\[
\begin{aligned}
D_\chi &\in [0.2249275125643,0.2249275125644],\\
R_\chi &\in [0.0047378307069,0.0047378307070],\\
C_\chi &\in [-0.0001415465838,-0.0001415465837],\\
Q_\chi &\in [0.0000000503479,0.0000000503480].
\end{aligned}
\]

The rational-weight amplitude required by the exact equation lies in \([2572.43473,2572.43474]\) and the normalized defect at the fitted amplitude lies in \([0.311342972,0.311342973]\). The fixed trial fails the azimuthal momentum balance at its fitted parameters independently of pressure, angular projection accuracy, and the coarser energy fitting quadrature. Different weights require the residual to vanish in different projections, so their required amplitudes can differ on this trial. [Exact weighted balance](exact_mean_swirl_balance.py) · [Saved trial](rotation-order7-rigid-energy-enstrophy-fit.json)

The exact signs \(D_\chi>0\), \(R_\chi>0\), and \(C_\chi-Q_\chi<0\) also give \(A>1588.5\) for this fixed shape at every positive squared length. This follows by dropping \(\lambda R_\chi\) from the positive numerator and comparing rational interval endpoints. Adjusting the length alone therefore cannot repair the fitted amplitude \(373.637285247\).

Let \(J_0,J_1\) be the squared spatial norms of \(\chi f e_\theta\) and its gradient in dimensionless coordinates, divided by \(\pi^2\). These are enclosed in \([0.0038138230790,0.0038138230791]\) and \([0.1004365747044,0.1004365747045]\), respectively. This test is divergence-free, so pressure and Leray projection do not affect the pairing. If \(E_\chi=(D_\chi+\lambda R_\chi+A(C_\chi-Q_\chi))/\pi^2\), Cauchy–Schwarz gives lower bounds \(\pi|A E_\chi|/(\lambda^{3/4}\sqrt{J_0})\) and \(\pi|A E_\chi|/(\lambda^{1/4}\sqrt{J_1})\) for the phase-averaged projected momentum defect in \(L^2_x\) and \(\dot H^{-1}_x\). At the fitted parameters the respective lower bounds exceed \(468.63\) and \(495.20\). [Exact dual test](exact_mean_swirl_balance.py)

A separate sampled inversion solves (S1) with the meridional mean and wave stress fixed. On a constant-coefficient manufactured input the upwind discretization decreases its core error from \(0.01036\) to \(0.00539\) on halving the spacing; the exponentially fitted discretization decreases it from \(0.00251\) to \(0.000689\). On the fitted profile at spacings \(0.075\) and \(0.0375\), the upwind peak swirl in the physical unit ball is \(7.47\) and \(23.29\), and the exponentially fitted values are \(33.82\) and \(126.56\). Enlarging the outer cylinder by half at the coarser resolution changes the latter peak by less than \(2\times10^{-11}\). The inverse row-sum norm of the exponentially fitted discrete operator grows from \(20.04\) to \(75.95\) across these refinements. This norm equals the largest solution value of the same discrete Dirichlet problem with source one, by positivity of the discrete inverse. The substantially increasing amplification persists despite the small algebraic solve defects. These grids do not yield a reliable repaired profile.

#### Eliminating the steady swirl equation at the critical dilation

For fixed smooth solenoidal meridional mean and smooth prescribed Reynolds stress with the axial regularity and decay above, (S1) has a unique bounded solution \(\Gamma\) with \(\Gamma=O(r^2)\) near the axis, provided \(0<g\le1/2\) and the envelope \(q\) decays by a positive power at infinity. This gives a way to solve one part of the coupled periodic profile equation exactly for prescribed mean meridional flow and wave stress.

For existence, solve the scalar elliptic Dirichlet problem with zero data on \([\delta,R]\times[-Z,Z]\). The bounded, nonnegative function \(H_q\) dominates all the solutions by the maximum principle. To verify boundedness, for large \(r\), \(-m'(s)/m(s)\ge gr/2\) when \(s\ge r\). Consequently \(H_q'(r)\le 2\sup_{s\ge r}q(s)/(gr)\), which is integrable at infinity. At zero, \(m(r)\) is comparable to \(1/r\), and the integral of \(m q\) is finite, so \(H_q=O(r^2)\). Interior elliptic estimates on fixed compact subsets of \(r>0\) give a limit along an exhaustion, with \(|\Gamma|\le H_q\).

For smoothness at the axis, lift \(h=\Gamma/r^2\) as in (S2). The bound makes \(h\) locally bounded. Its lifted equation has smooth coefficients and source across the axis, because the prescribed mean and stress are smooth and equivariant. The equation holds distributionally across the missing codimension-four axis by testing with a cutoff at distance \(\delta\). The integrals with one and two derivatives of the cutoff are respectively \(O(\delta^3)\) and \(O(\delta^2)\) on each compact cylinder, by boundedness of \(h\). Interior elliptic regularity makes the extension smooth.

For uniqueness and residual control one may compare bounded functions without imposing end-face decay. Let \(G(z)=\log(1+z^2)\). Its image under the scalar operator in (S1) is bounded below by \(-C\), since \(M_z\) is bounded, \(g zG'(z)\ge0\), and the reaction coefficient is nonnegative. The positive barrier \(1+(C+1)H_1(r)+G(z)\) then has nonnegative operator image and diverges on both types of outer face. At the axis it remains at least one. Compare two solutions on increasing rectangles using any positive multiple of this barrier and then let that multiple tend to zero. In the same proof, if \(\Gamma_0\) is a bounded trial with \(\Gamma_0=O(r^2)\) and its scalar residual is bounded by an envelope \(q_{
m def}(r)\), the difference between \(\Gamma_0\) and the exact solution is bounded by \(H_{q_{\rm def}}(r)\), with the same \(a(r)\). Thus a validated scalar residual and drift envelope would certify a swirl reconstruction independently of algebraic matrix convergence. The meridional and nonaxisymmetric equations remain coupled to this exact swirl.

#### A period bound from a distribution-function estimate

At \(g=1/2\), assume instead that the nonzero exact ordinary DSS profiles are smooth, with canonical stress pressure and the common bounds

\[
 \sup_s\|W(s)\|_\infty\le M_0,\qquad
 \sup_s\sup_{a>0}a\,|\{|W(s)|>a\}|^{1/3}\le K_0.
\]

There is a positive lower bound on the period depending only on \(M_0,K_0\). In particular, the relevant part of the previous compactness argument can be formulated without a prescribed pointwise spatial envelope. The new step is to prevent large velocity points from escaping to infinity as the period decreases.

There is a universal \(c_0>0\) with \(\|W(0)\|_\infty\ge c_0\). To see this, undo similarity scaling on negative times. Bounded mild local existence gives a forward lifespan at physical time \(-1\) of at least \(c\|u(-1)\|_\infty^{-2}\). A forward solution surviving past time zero agrees with the given solution up to zero by bounded mild uniqueness. In that case \(W(kS,y)=\sqrt{-t_k}\,u(t_k,\sqrt{-t_k}y)\to0\) at every fixed \(y\), where \(t_k=-e^{-kS}\), contradicting periodicity and nontriviality. The assumed bounds give \(W\) uniformly in \(L^4\) by integrating its distribution function. On closed negative-time slabs the projected quadratic stress is estimated by the heat kernel from \(L^{p/2}\) to \(L^p\) for any fixed \(p>3\), with time singularity \(t^{-1/2-3/(2p)}\). It is integrable at zero, so the projected variation-of-constants formula holds in \(L^p\) and gives strong continuity up to its finite starting slice. [Bounded-data local theory and smoothing](https://doi.org/10.3934/dcds.2010.27.231)

Pick a point \(y_*\) with \(|W(0,y_*)|\ge\kappa=c_0/2\), and write \(R=|y_*|\). The physical estimates on a fixed slab ending strictly before zero give \(\|\partial_t u\|_\infty\) and the profile spatial Lipschitz bound uniformly. The time-derivative estimate uses the bounded first and second spatial derivatives and the canonical pressure gradient estimate above. Choose \(\delta>0\) small enough, depending only on the common bounds, so that

\[
 |W(s,e^{s/2}y_*)|=e^{-s/2}|u(-e^{-s},y_*)|\ge\kappa/2
 \qquad(0\le s\le\delta).
\]

Taking \(s=jS\) gives high velocity at all the points \(e^{jS/2}y_*\) on the single slice \(W(0)\). At each point there is a ball of a fixed radius \(b>0\) on which \(|W(0)|>\kappa/4\), by the common Lipschitz bound. The distribution-function bound limits the number of disjoint such balls by a fixed \(N_0\ge1\), chosen from \((4K_0/\kappa)^3/|B_b|\). If \(R>0\), choose every \(J\)-th sample, with \(J=\max\{1,\lceil 4b/(SR)\rceil\}\). Consecutive selected centers are at least \(JSR/2\ge2b\) apart. There are at least \(\delta/(JS)\) selected points. Consequently

\[
 S+4b/R\ge\delta/N_0.
\]

For \(S\le\delta/(2N_0)\) this puts \(y_*\) in the fixed ball of radius \(8bN_0/\delta\). The case \(R=0\) already has this property.

The mean-stress estimate (S4) continues to hold under the new assumptions. The spatial derivative bounds, the canonical pressure derivative estimates, and the small-period estimate of the Reynolds stress use boundedness on fixed physical slabs. The invariant law for the mean needs only bounded \(M\) to obtain its fourth moment and its local density lower bound. The Bernoulli function has at most polynomial growth in the integrations since the stress pressure can be bounded using the local kernel subtraction and the uniform \(L^2\) norm of the stress in the far part. Thus the time means along a hypothetical sequence \(S\to0\) have a locally uniform limit that is curl-free, solenoidal and bounded. It must be constant. For every set \(E\) of finite measure, the distribution-function bound gives \(\int_E |M|\le(3/2)K_0|E|^{2/3}\) by integrating the level-set bound first in phase and then in the level variable. This inequality passes to the limit on balls, so the constant is zero. The fluctuations tend to zero locally uniformly as well. This contradicts the fixed lower velocity bound at the points \(y_*\) in the fixed ball. The argument concerns exact phase repetition. It allows arbitrary profiles with larger periods and does not assert global smoothness for general data.

The same proof works with a uniform \(L^p\) bound for any fixed \(p>3\) in place of the weak \(L^3\) bound. Chebyshev bounds the number of balls and Hölder bounds the mean on large balls. In the canonical pressure estimate the far kernel belongs to the conjugate space of \(L^{p/2}\) and the stress belongs to \(L^{p/2}\). This gives a period bound for the nonzero mild fixed points considered in `MildProfileCertificate.md` in terms of their uniform \(\dot H^1\) size alone. A bound in \(C_s\dot H^1_x\) yields an \(L^6\) bound by Sobolev. On a fixed negative-time slab it gives a uniform local existence interval in physical space. The \(L^6\)-to-\(L^\infty\) mild smoothing estimate on a shorter interval, applied before each chosen phase after shifting it to physical time \(-1\), then gives the needed uniform supremum bound. Every nonzero fixed point with period tending to zero must therefore have unbounded \(C_s\dot H^1_x\) size. [Mild fixed-point formulation](MildProfileCertificate.md) · [Kato, local \(L^p\) theory](https://doi.org/10.1007/BF01174182)

The comparison of two rational weights excludes retuning both amplitude and length for this fixed shape. For \(\chi=t^k\) the two linear coefficients are as above with \(-\frac12\Delta\chi=k(1-2k)t^{k+1}+2k(k+1)t^{k+2}\) and \((1-5g/2)\chi-(g/2)x\cdot\nabla\chi=(1-5g/2+kg)t^k-kg t^{k+1}\). From the exact integrals at \(g=1/2\), the required amplitude lines \(A_k=a_k+b_k\lambda\) satisfy

| Weight | Intercept enclosure | Slope enclosure |
| --- | ---: | ---: |
| \(t^3\) | \([1588.50555,1588.50556]\) | \([33.45998,33.45999]\) |
| \(t^4\) | \([1095.4052329,1095.4052330]\) | \([28.9015399,28.9015400]\) |

Both entries of the first line are strictly above the corresponding entries of the second. No positive squared length and nonzero amplitude can satisfy both necessary azimuthal projections for the frozen shape. This test can be applied to other shapes independently of their extremal Fourier mode or far-field trace. Exact beta integration gives \(E/\pi^2\in[0.2341856507,0.2341856508]\), \(D/\pi^2\in[1.7216244996,1.7216244997]\), \(D_2/\pi^2\in[31.5589714075,31.5589714076]\), and \(P/\pi^2\in[0.1183381831,0.1183381832]\), where \(D_2\) is the Laplacian square integral and \(P\) is the unit-amplitude stretching integral. Evaluating the scale and amplitude before rounding these moments confines the simultaneous energy and enstrophy balance to squared length \([29.4061483923,29.4061483924]\) and amplitude \([373.6372876181,373.6372876182]\). The two azimuthal projections still exclude the frozen shape. [Exact two-weight test](exact_mean_swirl_balance.py)

#### The mean meridional vorticity identity

For an axisymmetric mean, the invariant density \(w\) in (S3) can be taken axisymmetric and depends only on the meridional drift. Indeed the azimuthal drift acting on an axisymmetric density has zero weighted divergence. Write \(M=B+f e_\theta\), with \(B\) meridional, and set \(a_B=B+g y+\nabla\log w\), so \(\operatorname{div}(w a_B)=0\). For regular decaying means and stress, the scalar identity (S3) and the separate azimuthal momentum pairing combine to give

\[
 \int |\operatorname{curl}B|^2w
 = (2g-1)\int|a_B|^2w+\int F_{\rm mer}\cdot a_B\,w
   +\int \frac{(a_B)_r}{r} f^2w .
\tag{S5}
\]

To see this, pair the azimuthal velocity equation with \(f w\). Invariance integrates \(f(-\Delta+(M+g y)\cdot\nabla)f\) to \(\int|\nabla f|^2w\). The remaining terms are \(\int [r^{-2}+1-g+M_r/r]f^2w\). The vorticity of \(f e_\theta\) has squared magnitude \(f_z^2+(f_r+f/r)^2\), and is orthogonal to the curl of \(B\). Relative to the azimuthal gradient-square pairing, its cross term is \(\int (2f f_r/r)w=-\int f^2(\partial_r\log w)/r\,w\), by integration in cylindrical volume. Subtract the azimuthal pairing from (S3) and use \(a_0=a_B+f e_\theta\). The resulting coefficient of \(f^2\) is \(g+M_r/r+(\partial_r\log w)/r=(a_B)_r/r\), giving (S5).

The last term can be centered conditionally in the axial variable. Let \(q(r)=\mathbb E_w[f^2\mid r]\). The weighted divergence of \(a_B\) is zero, so testing it with a radial primitive with derivative \(q(r)/r\) gives \(\int (a_B)_r q(r)/r\,w=0\). Near the axis \(q(r)=O(r^2)\), and the tail of the primitive is controlled by the bounded velocity and the Gaussian invariant measure. At \(g\le1/2\) it follows that

\[
 \int |\operatorname{curl}B|^2w\le
 \|a_B\|_{L^2(w)}\left(\|F_{\rm mer}\|_{L^2(w)}
     +\left\|\frac{f^2-q(r)}r\right\|_{L^2(w)}\right).
\]

Thus the Reynolds forcing of the meridional mean and the axial variation of the squared mean swirl appear in separate terms. This identity supplies a diagnostic after reconstructing the swirl while keeping the meridional drift fixed.

The same shape fails even when every nonaxisymmetric wave is multiplied by a common real factor \(\gamma\), with amplitude and length also allowed to change. Put \(x=\gamma^2\). The mean renormalized energy divided by \(\pi^2\) lies in \([0.2342386114234,0.2342386114235]\), and the sum of the wave contributions lies in \([-0.0000529606239,-0.0000529606238]\). The global energy equation requires positive renormalized energy for a nonzero profile, so \(0\le x<4422.883\).

For this family the Reynolds term in each swirl test is multiplied by \(x\), while its other coefficients stay fixed. The required amplitude is \((D_k+\lambda R_k)/(xQ_k-C_k)\). Both denominators are positive for \(k=3,8\). On the entire energy-allowed range of \(x\), the constant and the coefficient of \(\lambda\) in

\[
 (D_3+\lambda R_3)(xQ_8-C_8)-(D_8+\lambda R_8)(xQ_3-C_3)
\]

are greater than \(0.0000132\) and \(0.000000028\), respectively, by rational interval comparison. Thus the amplitude required by the two tests cannot agree for any \(\lambda>0\) and any common wave multiplier. The proof uses the frozen mean and wave shapes. [Reproduce the family exclusion](verify_rigid_rescaling.py)

Four weights extend the exclusion to independent multipliers for the two retained harmonics. Let \(Q_{k,1}\) and \(Q_{k,2}\) be their separate Reynolds pairings for weight \(t^k\). If the mean swirl equations hold at any nonzero overall amplitude \(A\), the column with entries \(D_k+\lambda R_k\) is in the span of the three columns with entries \(C_k,Q_{k,1},Q_{k,2}\). Indeed the coefficients would be \(-A,A|\gamma_1|^2,A|\gamma_2|^2\) for arbitrary constant complex wave factors \(\gamma_1,\gamma_2\), with conjugate factors on the negative modes. For rows \(k=3,6,8,12\), the determinant of these four columns is affine in \(\lambda\). Exact interval evaluation bounds its constant term in \([-1.8385504,-1.8385503]\cdot10^{-27}\) and its slope in \([-1.9533,-1.9532]\cdot10^{-30}\), with all four columns divided by \(\pi^2\). Both coefficients are strictly negative. No positive squared length can make the determinant vanish, even without invoking either global scalar balance. This rules out independent amplitude and phase rescaling within this fixed family. [Reproduce the four-weight test with the independent option](verify_rigid_rescaling.py)

The invariant mean diagnostic (S3) was also sampled on the frozen energy and enstrophy fit. An exponentially fitted finite-state approximation to the axisymmetric invariant law was calibrated on the Ornstein–Uhlenbeck drift. At mesh spacings \(0.1,0.05,0.0375\) its radial second moment approaches \(2\) through \(2.00323,2.00088,2.00048\), and the axial second moment approaches \(1\) through \(1.00082,1.00020,1.00010\). For the fitted profile, the sampled left side of (S3) and the Cauchy upper bound on its forcing term are approximately \((104.36,3.72)\), \((111.09,3.82)\), and \((112.73,3.84)\) on the three tested grids. This is a diagnostic of insufficient mean forcing in the candidate and has no continuum invariant-density error enclosure.

### Changing the swirl to meet two fixed momentum tests

Keep the meridional mean and all wave coefficients of the frozen fit, and hold \(A,\lambda\) at the fitted values. The scalar azimuthal momentum operator in dimensionless coordinates is linear in the mean swirl. On tests in ordinary three-dimensional cylindrical volume its adjoint is

\[
 \mathcal L_\theta^*\psi
 =-\Delta\psi+\frac{\psi}{r^2}
   +\lambda[(1-4g)\psi-g x\cdot\nabla\psi]
   +A[-B\cdot\nabla\psi+(B_r/r)\psi].
\]

For fixed tests \(\psi_k=t^k f_0\), \(k=3,4\), use a correction in the span of \(\mathcal L_\theta^*\psi_3\) and \(\mathcal L_\theta^*\psi_4\). The coefficient matrix is the ordinary \(L^2\) Gram matrix of the two adjoints. Its determinant is positive by exact integration and the rational coefficients are rounded from a midpoint approximation to the exact two-equation solution. The correction is axisymmetric, solenoidal, and decays at least as \(\rho^{-7}\), preserving the leading trace. The two fixed test enclosures after correction are \([-6.5,3.6]\cdot10^{-10}\) and \([-6.3,3.8]\cdot10^{-10}\). The squared dimensionless adjustment divided by \(\pi^2\) is in \([0.0016650244,0.0016650245]\). The renormalized energy remains positive in \([0.2325204491,0.2325204493]\) with the same normalization. [Reproduce the rational change](two_swirl_moments.py)

Expanding the products in the adjoint produced severe cancellation in the floating-point replay. At dimensionless \((r,z)=(1/3,1/4)\), the sampled second radial derivative of the corrected swirl is about \(+120.54\) against the exact value near \(-3.42\). Sampling the factored adjoints and differentiating products with the product rule addresses that error. On the same \(194\)-by-\(48\) grid the steady weighted free-inverse defect is about \(830.97\), the fundamental defect \(14.46\), and the second-harmonic defect \(0.3063\), against \(624.34\), \(14.23\), and \(0.3063\) for the frozen input. The factored enstrophy check has a negative inferred squared length near \(-14.35\) at the tested amplitude, with the sampled drift pairing divided by its exact identity about \(1.0000388\). Independent degree-exact interval quadrature confirms that the squared length required by enstrophy at the tested amplitude lies in \([-14.343269990,-14.343269989]\). The two-moment correction therefore leaves a substantial defect and does not improve this candidate.

#### Short periods with rotation and a distribution-function bound

The same radius argument extends to rotated discrete self-similarity. In the convention

\[
 u(t,x)=(-t)^{-1/2}R_{\alpha s}W(s,e^{s/2}R_{-\alpha s}x),\qquad s=-\log(-t),
\]

suppose \(W\) repeats with period \(S\), and the smooth unforced profiles have common \(L^\infty\) and weak \(L^3\) bounds and canonical pressure as in the preceding section. Under these hypotheses there can be no sequence of nonzero profiles in either of the following regimes:

\[
 S\to0,\quad \alpha\to0,
 \qquad\text{or}\qquad
 |\alpha|\to\infty,\quad |\alpha|S\to0.
\tag{S6}
\]

The proof of the uniform lower bound on \(\|W(0)\|_\infty\) is unchanged, since rotations preserve the velocity norm. In the radius argument the repeated points on the zero slice are now \(e^{jS/2}R_{-\alpha jS}y_*\). The differences of their radii are the same as before and lower-bound the Euclidean distances. The large velocity remains in a fixed ball whenever \(S\) is sufficiently small, independently of the rotation speed.

Spatial derivatives through third order and pressure derivatives through second order are uniformly bounded on normalized negative physical-time slabs. The rotating similarity equation gives \(|\partial_s W|+|\nabla\partial_s W|\le C(1+|\alpha|)(1+|y|)\), with a constant independent of \(S,\alpha\). If \(M\) is the time mean, then \(|W-M|+|\nabla(W-M)|\le C(1+|\alpha|)S(1+|y|)\). Its equation is the stationary rotating equation with wave-stress force \(F=-\operatorname{div}\overline{(W-M)\otimes(W-M)}\).

For the small-speed regime use the shifted Bernoulli identity for this forced rotating mean. In addition to the vorticity term \(2\alpha(\operatorname{curl}M)_3\), its source has \(b\cdot F-\operatorname{div}F\) with \(b=M+y/2-\alpha Jy\). With \(w\) the invariant probability of \(\Delta-b\cdot\nabla\), testing therefore yields

\[
 \int |\operatorname{curl}M|^2w
 = 2\alpha\int (\operatorname{curl}M)_3w+\int F\cdot (b+\nabla\log w)w.
\]

The Gaussian relative Fisher identity bounds \(\|M+\nabla\log(w/\mu_{1/2})\|_{L^2(w)}\) by \(\|M\|_{L^2(w)}\). The additional angular drift in \(b+\nabla\log w\) has norm at most \(|\alpha|\|y\|_{L^2(w)}\). The second and fourth moments and local density lower bounds are uniform because the rotation contribution to the radial Lyapunov functions is zero. Absorbing the term linear in the vorticity gives local squared vorticity bounded by \(C_R[\alpha^2+(1+|\alpha|)^3 S^2]\). In the small-speed regime this tends to zero.

For the fast-speed regime average in angle as well. The stationary equation of \(M\) and its first spatial derivative imply

\[
 |\alpha\mathcal A M|+|\alpha\nabla\mathcal A M|\le C(1+|y|),
 \qquad \mathcal A M=(Jy)\cdot\nabla M-JM.
\]

For this bound the force and its first derivative need only the uniform spatial derivative estimates on the time slices. The average in time of the pressure derivatives already has the needed bounds. Thus \(M\) and its first derivatives differ from their angular averages by at most \(C(1+|y|)/|\alpha|\), by integrating the derivative of the rotated orbit. The joint phase and angular mean \(M_*\) satisfies a stationary equation with no rotation term. Its effective force is the divergence of the covariance of the rotated phase fields about \(M_*\). Those fluctuations and their first derivatives are bounded by \(C(1+|y|)[(1+|\alpha|)S+1/|\alpha|]\), so the nonrotating mean-stress argument (S3) makes \(\operatorname{curl}M_*\) tend to zero in local \(L^2\). In either regime the relevant means have curl-free, solenoidal, bounded limits, and the distribution-function bound forces those limits to be zero. The deviations from the means tend to zero locally, contradicting the radius and lower velocity bounds. Pineau and Vicol treat the corresponding regimes under a reciprocal-distance pointwise envelope, with a different relation between their large rotation threshold and the period. [Pineau–Vicol, Theorem 1.7](https://arxiv.org/html/2607.09619v2#S1.SS4)

More generally, any sequence in this distribution-function class with \(S_j\to0\) and nonzero velocity has the following compactness alternative. Rotate each axis to \(e_3\) and let \(\theta_j=\alpha_jS_j\) modulo \(2\pi\) tend to \(\theta_*\). On every fixed negative physical-time slab the velocities have a locally uniformly convergent subsequence by the common derivative bounds. The limit is a smooth mild solution there. The projected heat formula passes by local convergence of the stress and the integrable heat-kernel bound against the common bounded velocities on the slab. It inherits the uniform physical weak \(L^3\) bound by the distribution estimate, and the temporal Type I supremum bound.

The argument locating a large velocity in a fixed similarity ball applies after shifting to any phase. Thus for each fixed physical time \(t<0\), the limiting velocity has magnitude at least \(\kappa/\sqrt{-t}\) somewhere in \(B_{R\sqrt{-t}}\), with the same \(R,\kappa\). In particular \((0,0)\) is singular for the limit. This prevents the limit from losing the terminal concentration when taking \(S_j\to0\).

The exact discrete relation in physical variables is

\[
 u_j(e^{-k S_j}t,e^{-k S_j/2}R_{k\theta_j}x)
 = e^{k S_j/2}R_{k\theta_j}u_j(t,x),\qquad k\in\mathbb Z.
\]

For each fixed \(k\) it gives angular invariance of the limit under \(R_{k\theta_*}\). If \(\theta_*/(2\pi)\) were irrational, density of these rotations would give full axial symmetry. For each \(h\in\mathbb R\) choose integers \(k_j\) with \(k_jS_j\to h\) and take a further subsequence along which the rotations \(R_{k_j\theta_j}\) converge. The angular invariance of the limit cancels their contribution after passing to the discrete relation. The limit would therefore satisfy continuous nonrotating similarity. Its stationary profile has the common supremum and weak \(L^3\) bounds, and (S3) with zero stress forces it to be curl-free. Its bounded harmonic components are constant, and the weak \(L^3\) bound makes the constant zero. This contradicts the retained terminal concentration.

Consequently \(\theta_*\) is rational modulo \(2\pi\). If \(N\theta_*\in2\pi\mathbb Z\), the same exact discrete relation over \(N\) steps expresses rotated similarity with period \(S_j'=NS_j\) and speed \(\beta_j=(\theta_j-\theta_*)/S_j\), using real lifts near \(\theta_*\). These profiles retain the common supremum and weak \(L^3\) bounds. Since \(\beta_jS'_j\to0\), (S6) rules out subsequences where \(\beta_j\to0\) or \(|\beta_j|\to\infty\). Pass to a subsequence with \(\beta_j\to\beta_*\ne0\) finite. For any fixed \(h\in\mathbb R\), take integers \(k_j\) with \(k_jS'_j\to h\) and pass to the limit in the exact reparametrized discrete relation. It gives the continuous rotated similarity relation with speed \(\beta_*\). Thus the only remaining short-period limits are nonzero continuously rotating self-similar profiles of finite nonzero speed, with the discrete angular symmetry of the limiting rational angle. The finite-speed class remains open in this argument.

In fact only finitely many limiting rational angles are possible for fixed common bounds. Every nonzero continuously rotating profile in this class has speed at least a fixed \(\beta_0>0\) in magnitude, by the first regime of (S6) applied to the time-independent field in the rotating frame with arbitrary periods tending to zero. If the limiting angle has order \(N\), the continuously rotating profile has an ordinary similarity-frame period \(2\pi/(N|\beta_*|)\). The preceding ordinary lower period bound \(S_0\) then gives \(N\le2\pi/(\beta_0 S_0)\). Thus along a short-period sequence the rotation angle must, after subselection, approach one of a finite set of rational angles at order \(S_j\), with a nonzero finite speed after passing to a suitable multiple of the period.

#### A direct bound on the angular symmetry order

Fix the common velocity and weak \(L^3\) caps above. There are \(S_*>0\) and an integer \(N_*\) depending only on those caps such that a rotated discretely self-similar profile with \(S\le S_*\) and exact \(N\)-fold angular symmetry about its rotation axis for \(N\ge N_*\) must vanish. Its angular step per period is arbitrary. In particular, a continuously rotating profile in the same class has bounded angular symmetry order regardless of its speed.

For the proof, let \(T_\varphi W(y)=R_{-\varphi}W(R_\varphi y)\), and write \(Q\) for the full angular averaging operator. Pointwise bounds on derivatives through order two imply a bound \(C(1+|y|)\) on the derivative in \(\varphi\) of the orbit and its first spatial derivative. By exact \(N\)-fold invariance this orbit is periodic with period \(2\pi/N\). Its average over one such interval equals \(QW\). Thus at each similarity time

\[
 |W-QW|+|\nabla(W-QW)|\le C(1+|y|)/N.
\]

Apply \(Q\) to the rotating evolution equation before estimating the time derivative. The rotation generator averages to zero. The common derivative and pressure estimates bound \(|\partial_s QW|+|\nabla\partial_s QW|\) by \(C(1+|y|)\), independently of the speed. With \(M_*\) the joint phase and angular mean, averaging the two differences gives

\[
 |T_\varphi W-M_*|+|\nabla(T_\varphi W-M_*)|
 \le C(1+|y|)(S+1/N).
\]

The joint mean satisfies the nonrotating forced stationary equation. Its force is minus the divergence of the joint covariance, whose pointwise bound is \(C(1+|y|)^2(S+1/N)^2\) after taking the divergence. Equation (S3), the uniform fourth invariant moment and the local lower density bound give \(\int_{B_R}|\operatorname{curl}M_*|^2\le C_R(S+1/N)^2\). If no pair \(S_*,N_*\) existed, take a sequence with \(S\to0\) and \(N\to\infty\). The ordinary compactness and distribution-function argument makes the means converge locally to zero along a subsequence, and the fluctuation estimate gives the same limit for the profiles. The speed-independent radius bound and universal lower velocity bound contradict this. A continuously rotating solution admits arbitrarily small periods in its stationary rotating frame, so the same conclusion follows in that class.

#### A neighborhood of the critical dilation under weak \(L^3\) bounds

The steady and short-period exclusions near \(g=1/2\) also hold under common bounds on the velocity and its weak \(L^3\) norm, without a pointwise decay envelope or a global enstrophy hypothesis. In particular there is a common neighborhood of \((g,\alpha)=(1/2,0)\) containing no nonzero stationary rotating profiles, and positive cutoffs in \(|g-1/2|\) and \(S\) excluding ordinary periodic profiles. The profiles here give bounded mild solutions on compact negative physical-time slabs for the time-dependent viscosity below.

For \(t<0\) put \(\tau=-t\) and \(u(t,x)=\tau^{-(1-g)}U(-\log\tau,\tau^{-g}x)\), where \(U\) is in the fixed orientation. The transformed unforced equation has viscosity \(\nu(t)=\tau^{2g-1}\). Let \(g\) range in a fixed compact subinterval of \((0,1)\) about \(1/2\), with upper endpoint \(g_+\). The projected heat propagator from \(a\) to \(t\) applied to the divergence of the quadratic stress has \(L^\infty\) bound proportional to \((\int_a^t\nu(b)\,db)^{-1/2}\). On \([-1,0)\), for \(g\le1/2\) the integral of viscosity is at least \(t-a\); for \(g\ge1/2\) it is at least \((t-a)^{2g}/(2g)\) by the power difference formula. The time integral of the kernel bound is therefore uniformly finite, controlled by the integral of \(h^{-\max(1/2,g_+)}\) from zero to one. The usual bilinear contraction in bounded velocity then extends uniformly small data at \(t=-1\) as a bounded mild solution up to \(0\). A nonzero steady rotating or periodic profile has recurring phases with nonzero supremum and hence unbounded physical supremum, since \(1-g>0\). Uniqueness on compact negative slabs shows that the profile velocity at every similarity phase must exceed a common positive supremum threshold.

For each compact negative physical-time slab the viscosity and the rescaling are uniformly bounded above and below. Heat-kernel smoothing and the canonical pressure split yield the same uniform spatial derivative and physical time-derivative bounds used at \(g=1/2\). The rescaled physical weak \(L^3\) bound on such a slab has the factor \(\tau^{2g-1}\), which is bounded there. The radial packing argument for short periods uses the separation of radii \(e^{gjS}|y_*|\), and remains uniform since \(g\) stays bounded below. For stationary rotating profiles, arbitrary short periods are available in the rotating frame. Thus at the zero phase the high velocity is in a fixed ball in both cases, uniformly as the periods shrink.

For stationary rotating profiles approaching \((1/2,0)\), the variable-dilation shifted identity bounds \(\int|\Omega|^2w_g\) by a quantity tending to zero, using the uniform velocity and Gaussian moment bounds. For ordinary periodic profiles with \(g\to1/2\) and \(S\to0\), the covariance force of the phase mean is \(O(S^2(1+|y|)^2)\). Equation (S3) bounds its invariant enstrophy by \(C(|2g-1|+S^2)\). The invariant lower density on fixed balls holds uniformly in both cases. The local limits are therefore bounded, curl-free and solenoidal, and the weak \(L^3\) constraint makes the constant limits zero. This contradicts the high velocity in the fixed ball. The same argument with the joint mean extends the high angular symmetry exclusion to a fixed neighborhood of the critical dilation, because its force is \(O((S+1/N)^2(1+|y|)^2)\). These exclusions constrain only the small-speed, short-period or high-symmetry parts of the unforced continuation family.

#### Large angular symmetry order without a period assumption

Fix common bounds \(M_0,K_0\) on the velocity supremum and its weak \(L^3\) norm in similarity variables. There is a neighborhood of \(g=1/2\) and a finite upper bound on the exact cyclic angular symmetry order of a nonzero unforced solution obeying these bounds for all similarity times. The result applies to the physical bounded mild class on compact negative-time slabs described above. There is no assumption on periodicity or rotation speed.

First consider exact axial symmetry and write \(r=|y_\perp|\). The angular momentum \(\Gamma=rU_\theta\) solves \((\partial_s+L)\Gamma=0\), with \(L\) the scalar operator on the left of (S1) and with instantaneous meridional coefficients. Set \(a=-M_0\), \(q(r)=1+r^2\), and use the same explicit radial integral \(H_q\) as in the preceding swirl estimate. For \(\Psi=1+H_q\), its radial transport-diffusion image is at least \(q\). The function \(H_q\) is \(O(r^2(1+|\log r|))\) at zero and grows comparably to \(r^2\) at infinity, with constants uniform for \(g\) in a fixed compact positive interval. For the latter assertion use \(m(s)/m(r)\le e^{-gr(s-r)/2}\) for \(s\ge r\) and \(r\ge2M_0/g\) in the upper bound on \(H_q'\). For the lower bound restrict its integral to \([r,r+1/r]\), on which the ratio is bounded below and \(q\ge r^2\). Integrating bounds comparable to \(r\) gives the stated growth. Consequently \(q\ge\eta\Psi\) for a uniform \(\eta>0\).

Take \(G(z)=1+\epsilon\log(1+z^2)\). Since the dilation term in its image is nonnegative, \((-\partial_z^2+(U_z+gz)\partial_z)G\ge-\epsilon(2+M_0)G\). If \(2g-1\le\eta/4\) and \(\epsilon(2+M_0)\le\eta/4\), the product satisfies \(L(\Psi G)\ge(\eta/2)\Psi G\) uniformly in phase. The ratio \(|\Gamma|/(\Psi G)\) is uniformly bounded and goes to zero at the axis and at both types of spatial infinity because \(|\Gamma|\le M_0r\). For any \(s_0<s\), the scalar comparison principle with the supersolution \(e^{-(\eta/2)(s-s_0)}\Psi G\) gives

\[
 \sup_{r,z}\frac{|Gamma(s,r,z)|}{\Psi(r)G(z)}
 \le e^{-(\eta/2)(s-s_0)}\sup_{r,z}\frac{|Gamma(s_0,r,z)|}{\Psi(r)G(z)} .
\]

One may apply the principle to the quotient on rectangles away from the axis and take them to the whole meridional plane using its uniform boundary decay on finite time intervals. Sending \(s_0\to-\infty\) eliminates the swirl. This is a similarity-variable version of the angular-momentum method for axial Liouville theorems. [Koch, Nadirashvili, Seregin and Šverák, Section 5](https://arxiv.org/abs/0709.3599)

Once the swirl vanishes, \(h=\Omega_\theta/r\) extends smoothly by the axisymmetric lift to \(\mathbb R^5\). Its vorticity equation is

\[
 \partial_s h-\Delta_5 h+(gY+B)\cdot\nabla_5h+(1+g)h=0,
 \qquad B=(U_r X/r,U_z),\quad Y=(X,z),\quad r=|X|.
\]

Curl of the dilation and reaction terms contributes \(\Omega+g(y\cdot\nabla)\Omega\). On division by \(r\), the transport yields \((U_r/r+g)h\), and vortex stretching cancels \((U_r/r)h\). Uniform spatial derivatives from the normalized mild slabs bound \(h\) even at the axis. The positive reaction gives exponential decay of \(\|h\|_\infty\) from any initial phase by comparison. For example, a sufficiently large constant plus \(|Y|^2\) is a positive supersolution for the operator with reaction halved, so it justifies comparison at spatial infinity. Letting the initial phase tend to minus infinity gives \(h=0\). The velocity is now bounded, curl-free and solenoidal, hence constant in space. Its weak \(L^3\) norm forces it to vanish.

To pass from axial symmetry to sufficiently large exact cyclic order, suppose there were nonzero examples with \(N_j\to\infty\), with \(g_j\) in a compact neighborhood where the preceding axial argument applies. The small-data contraction for the time-dependent physical viscosity shows that \(\sup_s\|U_j(s)\|_\infty\geepsilon_0>0\) for each nonzero trajectory even without recurrence. Otherwise start at arbitrarily early physical times \(-T\), rescale to the unit interval and apply the small-data bound up to zero. At each fixed negative physical time the resulting bound is \(O(T^{-(1-g_j)})\), which tends to zero for each \(j\). Translate the similarity time so that a slice of supremum at least \(\epsilon_0/2\) is at physical time \(-1\). The equation and both similarity caps are invariant under this phase translation.

Uniform Lipschitz bounds put a fixed-radius ball of velocities above \(\epsilon_0/8\) around a point of magnitude above \(\epsilon_0/4\) in that slice. Its cyclic orbit has the same property. If its distance \(r_j\) from the axis were unbounded, one could choose an unbounded number of pairwise disjoint such balls by spacing the orbit points along the circle. More precisely the number is bounded below by a positive constant times the smaller of \(N_j\) and \(r_j\) divided by the ball radius. The common weak \(L^3\) bound forbids this. Align the axes and translate along each axis in the physical variables to place these points in one fixed ball. That translation commutes with the cyclic rotation and leaves both spatial norms unchanged on every time slice. Compactness on negative physical-time slabs yields a nonzero limit, after passing to \(g_j\to g_*\). The time-dependent heat formulas pass to the limit by the common bounds and local convergence, and each spatial distribution bound passes by restriction to compact sets. The limiting physical flow is axisymmetric because every axial rotation is a limit of rotations from the cyclic groups. Its rescaled flow has the same bounds for all similarity times with the limiting \(g_*\), contradicting the axial result. This proves the finite symmetry-order bound without a period restriction. It does not compute a bound low enough to test the order nineteen in the manuscript.

One can also obtain a cutoff without passing to a limiting solution. At each time let \(M\) be the angular average and \(v=U-M\). The angular orbit derivative gives \(|\nabla^j v|\le C_j(1+r)/N\) for \(0\le j\le 3\), using the common derivative bounds through order four. The radius here is distance to the axis, so the estimate is uniform in the axial coordinate. The force \(F=-\operatorname{div}\overline{v\otimes v}\) of the angle-averaged equation satisfies \(|\nabla^jF|\le C(1+r)^2/N^2\) for \(0\le j\le2\). Use the radial barrier for \(q=1+r^4\) in the equation for mean angular momentum. The barrier grows comparably to \(1+r^4\), by the same upper and lower tail integrals. In a possibly smaller common neighborhood of the critical dilation it has a strict supersolution margin after multiplication by \(G(z)\). Comparison with the source \(rF_\theta\), first sending the initial phase to minus infinity and then letting the logarithmic end-face barrier coefficient decrease to zero, gives

\[
 |r M_\theta|\le C N^{-2}(1+r^4)
\]

uniformly in time and height. With \(f=M_\theta\), smoothness at the axis gives \(|f|\le C r\). Combining the two bounds gives \(\sup_{r\le2,z}|f|\le C/N\). Finite differences with step \(N^{-1/2}\) and the uniform second derivative bound give \(|\partial_r f|+|\partial_z f|+|f|/r\le C N^{-1/2}\) on \(r\le1\). On any fixed larger radial cylinder the same upper bound holds with a cylinder-dependent constant, since the swirl itself is already \(O(N^{-2})\) away from the axis.

The meridional vorticity divided by \(r\) solves the lifted equation with reaction \(1+g\) used above, now with forcing \(\partial_z(f^2)/r^2+(\operatorname{curl}F)_\theta/r\). For \(r\le1\), the first term is at most \(C N^{-1/2}\) because \(f/r=O(N^{-1/2})\) while \(\partial_z f/r\) is uniformly bounded by a second derivative. The second term is \(O(N^{-2})\) there by smooth axial symmetry and the derivative bound on \(F\). For \(r\ge1\), the two terms are bounded by \(C N^{-2}(1+r)\), using the angular momentum bound and the uniform \(\partial_z f\) cap. A large constant plus \(r^2\) gives a supersolution for this lifted operator with a positive reaction margin. The same end-face and initial-phase comparison bounds the lifted vorticity by \(C N^{-1/2}(1+r^2)\). Adding the mean swirl vorticity and the angular fluctuations therefore gives \(\sup_{r\le R,z}|\operatorname{curl}U|\le C_R N^{-1/2}\) for each fixed radial cylinder, uniformly in time.

After angular packing locates the radial coordinate of a high-velocity point, a cutoff Biot–Savart formula on a ball of radius \(L\) about that point bounds its velocity by \(C K_0/L+C L\sup_{B_{2L}}|\operatorname{curl}U|\). The first term bounds the two cutoff sources using \(\int_E |U|\le(3/2)K_0|E|^{2/3}\) on the annulus and the inverse-square kernel. Choose \(L\) to make this term smaller than half the fixed high velocity threshold, and then choose \(N\) to make the second term smaller than the other half. This gives a direct route to a symmetry cutoff from derivative, distribution and barrier bounds. The worst-case radial drift in the barrier can make the resulting constants large.

### Prescribing the azimuthal mean force by wave phases

There is an exact way to construct waves that supply a prescribed compactly supported azimuthal mean force. Let \(F_\theta(r,z)\) be smooth with support in a meridional rectangle away from the axis and with \(\int r^2F_\theta\,dr\,dz=0\). Set \(G=-r^2F_\theta\), \(g_0(z)=\int G(r,z)\,dr\), and choose a smooth compactly supported radial \(\chi\) of integral one inside the rectangle. Then

\[
 S_r(r,z)=\frac1{r^2}\int_0^r [G(\rho,z)-\chi(\rho)g_0(z)]\,d\rho,\qquad
 S_z(r,z)=\frac{\chi(r)}{r^2}\int_{-\infty}^z g_0(\zeta)\,d\zeta
\]

are smooth, supported in the same meridional rectangle, and satisfy \(-\partial_rS_r-2S_r/r-\partial_zS_z=F_\theta\). The total torque condition is necessary for compactly supported stresses of this form by integrating the weighted divergence.

To realize \(S_r\), choose a smooth real amplitude \(a\) supported off the axis and strictly positive on a neighborhood of the support of \(S_r\), and integrate \(\partial_r\psi=-rS_r/(2ma^2)\), extending this derivative by zero off the region where the amplitude is positive. Let \(f=a e^{i\psi}\), and take the real wave to be the curl of \(2\operatorname{Re}(f e^{i(m\phi+n\omega s)})e_z\). Its complex radial and azimuthal velocity coefficients are \(im f/r\) and \(-\partial_r f\). The angular stress is therefore \(T_{r\theta}=-2m a^2\partial_r\psi/r=S_r\), with \(T_{z\theta}=0\). The compact support of the differentiated phase inside the positive-amplitude region makes the wave smooth everywhere. Likewise use a vector potential in the \(e_r\) direction for \(S_z\), with \(\partial_z\psi=-rS_z/(2ma^2)\). Its azimuthal and axial velocity coefficients are \(\partial_z f\) and \(-im f/r\), giving \(T_{z\theta}=S_z\) and \(T_{r\theta}=0\). The arbitrary ambient phase where the prescribed stress vanishes has no effect on the required torque.

Give the two waves different nonzero absolute angular orders so that their products do not contribute to the angle-averaged stress. Orders and frequencies \((m,n)=(N,1),(2N,2)\) keep one common rotation rate and preserve \(N\)-fold symmetry. If the target force is odd in \(z\), then \(S_r\) is odd and \(S_z\) even. Realize half of each stress and add the half-turn images of the waves with the same positive temporal frequencies and reflected angular orders. They then give the requested stress under joint phase and angle averaging. In the half-turn construction, mixed products of a wave and its image can contribute additional axisymmetric time harmonics. The construction solves only the stationary mean azimuthal force requirement.

For either single-component construction, the sum of the averaged energies in the two excited velocity components is \(2(m^2a^2/r^2+|\partial_j a|^2+a^2|\partial_j\psi|^2)\), with \(j=r\) or \(z\). It is at least \(2|S_j|+2|\partial_j a|^2\) by the arithmetic–geometric mean inequality. The meridional mean and the wave equations still depend on this additional energy and on the remaining stress components. The phase construction gives a new direction for changing the shapes after the fixed two-wave family fails the exact swirl tests.

#### Twisting an existing family of solenoidal waves

A common spatial twist changes the azimuthal force of existing waves while preserving their meridional stress. For each nonzero azimuthal harmonic \((m,n)\), write its cylindrical velocity coefficient as \((v_r,v_\theta,v_z)\), and let \(b=(v_r,v_z)\). For a real smooth function \(\chi(r,z)\), replace the coefficient by

\[
 b^\chi=e^{im\chi}b,\qquad
 v_\theta^\chi=e^{im\chi}\bigl(v_\theta-r b\cdot\nabla_{r,z}\chi\bigr).
\]

In the cylindrical divergence, the derivative of \(e^{im\chi}\) applied to \(b\) cancels the change of the azimuthal component. This is also the velocity push-forward by the volume-preserving coordinate twist \((r,\phi,z)\mapsto(r,\phi-\chi(r,z),z)\), with the original axisymmetric mean held fixed instead of twisted. Conjugacy is preserved. An odd twist in \(z\) also preserves the half-turn symmetry about the first coordinate axis. For a rapidly decaying smooth twist, the leading tail is preserved as well.

Write \(H=\overline{v_{\rm mer}\otimes v_{\rm mer}}\) for the original real symmetric meridional stress and \(T=\overline{v_{\rm mer}v_\theta}\), with joint phase and angular averaging when necessary. Then

\[
 H^\chi=H,\qquad T^\chi=T-rH\nabla\chi,\qquad
 F_\theta^\chi=F_\theta+r^{-2}\operatorname{div}_{r,z}(r^3H\nabla\chi).
\]

Thus the phase correction to the mean torque is a linear elliptic operator wherever \(H\) is positive definite. A finite collection of torque moments can be imposed by choosing \(\chi=\sum_j a_j\eta_j\) and solving with the Gram matrix \(G_{ij}=\int r^3 \nabla\eta_i\cdot H\nabla\eta_j\,dr\,dz\). A sufficient condition for invertibility is that these gradients be linearly independent on an open set where \(H\) is positive definite. Testing the weighted torque against \(\eta_i\) changes it by \(-\sum_jG_{ij}a_j\), by integrating the meridional divergence. This can be done even when the full radial-axial problem degenerates in the far field.

The change in the angular component of the integrated wave energy, omitting the common azimuthal volume factor, is exactly

\[
 -2\int r^2 T\cdot\nabla\chi\,dr\,dz+\int r^3\nabla\chi\cdot H\nabla\chi\,dr\,dz .
\]

Its first variation along a direction \(\eta\) is minus twice the corrected torque moment \(\int r^2 F_\theta^\chi\eta\). Thus the same matrix controls the energetic cost of imposing the finite moments. The azimuthal normal stress also changes and feeds the meridional equation. For rational decaying \(\chi\), the changed coefficient can be differentiated after factoring out its new phase. The product phases add with the azimuthal indices and cancel in the averaged squares and cubic enstrophy pairing. Those scalar quantities still admit factored rational integration. This gives a way to change the wave shapes while keeping divergence, angular symmetry and the tail, and to test the remaining equations afterward.

There is an energetic lower bound on every common twist that imposes the same moments. Put \(J(\chi)=\int r^3\nabla\chi\cdot H\nabla\chi\), and let \(b_i=\int r^3\nabla\eta_i\cdot H\nabla\chi\) be the required increments with sign reversed from the torque increments. Orthogonal projection in this quadratic form gives \(J(\chi)\ge b^T G^{-1}b\). Equality holds for the finite-span twist. Here \(J\) is the energy in the added azimuthal coefficient after extracting the common phase, so it is defined independently of the possibly infinite kinetic energy of the leading tail. For the optimal finite-span twist at a common wave squared multiplier \(x>0\), suppose the untwisted torque vector before the wave rescaling is \(Q\) and the target torque vector is \(Q_*\). The coefficient vector is \(G^{-1}(Q-Q_*/x)\), and the renormalized wave energy after the twist is

\[
 x\bigl(E_{w,0}-Q^T G^{-1}Q\bigr)+x^{-1}Q_*^T G^{-1}Q_* .
\]

This follows by inserting the coefficient vector into the quadratic energy identity and cancelling the linear cross terms.

For the order-seven frozen profile at the simultaneous energy and enstrophy scales, use \(\eta_k=t^k M_\theta/r\) for \(k=3,8\). A sampled \(112\)-by-\(32\) calculation gives \(G_{33}\simeq 5.08902\cdot10^{-7}\), \(G_{38}\simeq5.05448\cdot10^{-8}\), and \(G_{88}\simeq9.45030\cdot10^{-9}\), normalized by \(\pi^2\). The required vector is approximately \((-0.000833276,-0.000136781)\). The minimum coefficient energy \(J\) is about \(2.02\) in the same normalization, compared with \(0.2342\) for the entire original renormalized energy. Its particular two-moment twist has sampled azimuthal phase changes of order thousands of radians before taking the angle modulo a full turn. The meridional stress stays unchanged in this calculation. Repeating on the independent figure-based half-step order-nineteen trial at amplitude \(40\) and squared length \(440.64\) gives a change in renormalized energy of about \(18{,}590\). These are finite-grid evaluations of the twist energy, separate from solving the remaining momentum equations.

The same order-seven Gram matrix has a separate certified enclosure from the factor quadrature. After the \(\pi^2\) normalization, \(G_{33}\in[5.0890217881,5.0890217882]\cdot10^{-7}\), \(G_{38}\in[5.054482501,5.054482502]\cdot10^{-8}\), and \(G_{88}\in[9.45030252,9.45030253]\cdot10^{-9}\). Combining with the exact linear and quadratic moment coefficients gives minimum added coefficient energy in \([2.023096864222,2.023096888302]\) and finite-span twisted renormalized energy in \([2.257510317690,2.257510344396]\). For this twist at the old squared length the kinetic balance could therefore hold only if the new dimensionless dissipation divided by \(\pi^2\) were below \(16.596172\).

One further pressure-free estimate uses the angular part of dissipation. With \(g_\eta=r\,v_{\rm mer}\cdot\nabla\eta\) and the natural joint phase–space pairing, the target torque is \(Q_*=\langle g_\eta^\chi,v_\theta^\chi\rangle\). Cauchy–Schwarz after moving a cylindrical radius across the pairing gives \(|Q_*|\le \|r g_\eta\|_2\|v_\theta^\chi/r\|_2\), since the common twist preserves the pointwise magnitude of \(g_\eta\) on each Fourier harmonic and hence the weighted norm. The Cartesian angular derivative in the harmonic \(m\) acts on the cylindrical components by \(imI+J\), whose smallest singular value is \(|m|-1\) for \(|m|\ge1\). Therefore \(\|\nabla v^\chi\|_2\ge (N-1)|Q_*|/\|r g_\eta\|_2\) for angular order \(N\). The mean is orthogonal to the waves in this square norm. This separates a necessary lower bound on dissipation from the energy cost of satisfying the torque.

With two or more torque moments, orthogonal projection gives the corresponding matrix version. Let \(\widetilde G_{ij}=\langle r g_{\eta_i},r g_{\eta_j}\rangle\). The common phase factor on each harmonic preserves this matrix. Then \(\|v_\theta^\chi/r\|_2^2\ge Q_*^T\widetilde G^{-1}Q_*\) whenever \(\widetilde G\) is positive definite, and the wave dissipation is at least \((N-1)^2Q_*^T\widetilde G^{-1}Q_*\). Both Grammian checks use exact-degree factor quadrature. [Repeat the Gram bounds](twist_torque_gram.py)

For this order-seven checkpoint the weighted entries \((\widetilde G_{33},\widetilde G_{38},\widetilde G_{88})\) lie in \([3.4519340317,3.4519340318]\cdot10^{-7}\), \([2.500496835,2.500496836]\cdot10^{-8}\), and \([3.58350481,3.58350482]\cdot10^{-9}\) after division by \(\pi^2\). At the original balanced length, the lower-bound expression \(36Q_*^T\widetilde G^{-1}Q_*\) lies in \([191.0690472650,191.0690500170]\), well above the kinetic-balance requirement for the least-energy twist. The first moment alone gives a lower bound above \(72.42194\).

In fact the lowest-action twist for the two moments fails the kinetic balance for every \(0<\lambda\le418\) at amplitude in \([373.6372876181,373.6372876182]\). For each \(\lambda\), put \(Q_*=C+(D+\lambda R)/A\) in the two moments. The certified lower bound on \(4D_{\rm new}-\lambda E_{\rm new}\) is

\[
 144Q_*^T\widetilde G^{-1}Q_* - \lambda\bigl(E_0-Q^TG^{-1}Q+Q_*^TG^{-1}Q_*\bigr).
\]

This is a cubic in \(\lambda\), with every Bernstein coefficient strictly positive after subdividing the interval at \(20\) and \(400\). The bound concerns the minimum-action twist for the frozen meridional wave shapes. It leaves other changes of wave shape and larger twist corrections open. [Exact energy-gap arithmetic](verify_twist_balance.py)

### Exponentially large swirl response can occur for bounded meridional drift

At \(g=1/2\), the large amplification observed in some swirl inversions can occur even at the level of the exact equation. For large \(R\) there are smooth compactly supported solenoidal meridional means \(B\) with \(\|B\|_\infty\le C R\) and uniform derivative bound, and smooth compactly supported normalized swirl sources \(q\) with \(\|q\|_\infty\le1\), for which the solution of (S1) has \(\Gamma(R,2R)\ge c\exp(c R^2)\). The drift can have the half-turn symmetry and the source can be odd in \(z\). In this case the azimuthal force \(q/r\) has zero total torque and can be realized by the phase construction above.

To construct the drift, set \(Z=2R\), \(b_*=gR+1/R\), and prescribe the stream function

\[
 \psi(r,z)=b_*r(z-Z)-\tfrac12 g Z r^2
\]

on the rectangle \(|r-R|<R/2,\ |z-Z|<R/2\). Extend it by multiplying with a smooth cutoff supported in a larger rectangle away from the axis and from the plane \(z=0\), and subtract its reflected copy in the lower half-space. The formulas \(B_r=-\partial_z\psi/r,\ B_z=\partial_r\psi/r\) give exact solenoidality and the desired symmetry. The stream function is of order \(R^3\) on its support, and the cutoff varies on scale \(R\), giving the stated velocity and derivative bounds. In the upper rectangle the generator opposite to the scalar swirl operator is \(\partial_r^2+\partial_z^2+a_r\partial_r+a_z\partial_z\), with

\[
 a_r=-g(r-R)+\frac{r-R}{rR},\qquad
 a_z=-(g+b_*/r)(z-Z).
\]

Thus for \(V=(r-R)^2+(z-Z)^2\) its image is at most \(4-g V\) there when \(R\) is sufficiently large. For \(a=g/8\), the generator applied to \(e^{aV}\) is bounded above by a fixed constant \(C_0\), since it is bounded by \(e^{aV}[4a-agV/2]\). Stop the diffusion at its exit time \(\tau\) from the rectangle, starting at its center. Itô's formula gives \(\mathbb P(\tau\le t)\le(1+C_0t)e^{-aR^2/4}\) because the exit boundary has \(V\ge R^2/4\). Taking \(t=e^{aR^2/4}/(4C_0)\) yields \(\mathbb E(\tau\wedge t)\ge t/2\) for large \(R\).

Choose the swirl source equal to one on the upper rectangle, nonnegative on the upper half-space, and extend it by odd reflection. The bounded solution of (S1) is odd, with zero data at the axis and on the symmetry plane. The maximum principle with the preceding logarithmic cutoff barrier gives \(\Gamma\ge0\) in the upper half-space. Its stochastic representation stopped in the rectangle then bounds its center value below by \(\mathbb E(\tau\wedge t)\). This example concerns only the scalar response for prescribed meridional drift and torque. It explains why a uniform inverse estimate solely in terms of the drift magnitude may allow very large swirl responses, even with the half-turn symmetry and an admissible mean torque.

The same drift gives a small Dirichlet eigenvalue on the disk \(V<R^2/4\) contained in the rectangle. The positive function \(w=1-\exp(a(V-R^2/4))\) vanishes on the boundary and satisfies \(Lw\le 2C_0e^{-aR^2/4}w\), where \(L\) is the critical scalar swirl operator. In the region where the generator image of \(e^{aV}\) can be positive, \(V\le8/g\) and \(w\ge1/2\) for large \(R\). In the rest of the disk that image is nonpositive. Pairing the differential inequality with the positive adjoint principal Dirichlet eigenfunction bounds the principal eigenvalue above by \(2C_0e^{-aR^2/4}\). This is a finite-domain statement and does not assert an eigenmode for the full coupled profile operator.

### Reconstructing the mean angular energy from the meridional equation

For a stationary mean with meridional velocity \(B\), swirl \(f\), and prescribed meridional wave stress \(H\), the azimuthal wave variance can be tested without solving for pressure or applying a swirl inversion. Write \(h=(\operatorname{curl}B)_\theta/r\), let \(V_\theta=\overline{v_\theta^2}\), and denote by \(F_H\) the meridional force from \(H\) alone. Its two components are

\[
 (F_H)_r=-\partial_r H_{rr}-H_{rr}/r-\partial_z H_{rz},\qquad
 (F_H)_z=-\partial_r H_{rz}-H_{rz}/r-\partial_z H_{zz}.
\]

The mean meridional force is \(F_H+(V_\theta/r)e_r\), because the azimuthal normal stress contributes a centrifugal term. Thus with \(\mathscr L_B=-\Delta_5+(gY+B)\cdot\nabla_5+(1+g)\),

\[
 \mathscr L_B h=\frac{\partial_z(f^2+V_\theta)}{r^2}
                  +\frac{(\operatorname{curl}F_H)_\theta}{r}.
\]

For a decaying profile this reconstructs the total angular energy at every meridional point from \(B,H\) by integrating the right combination toward positive axial infinity. In particular the reconstruction must be nonnegative and at least \(f^2\). The cylindrical covariance gives a stronger necessary condition. If \(T=\overline{v_{\rm mer}v_\theta}\), positivity yields \(T^T H^\dagger T\le V_\theta\), where \(H^\dagger\) denotes the inverse on the range and zero on its orthogonal complement. At each point \(T\) lies in that range. A common twist retains \(H\) and the value of \(V_\theta-T^TH^\dagger T\), by completing the square in the exact stress variation. Hence any such twist is excluded at points where the meridionally reconstructed angular energy is below \(f^2+V_\theta-T^TH^\dagger T\) evaluated on the original checkpoint.

The covariance inequality also couples this reconstruction to the required integrated torque. Let \(K=f^2+V_\theta\) be the reconstructed quantity, and let \(F_\theta\) be required by the azimuthal mean equation. For every compactly supported meridional test \(\eta\),

\[
 \left|\int r^2 F_\theta\eta\,dr\,dz\right|
 \le \int r^2\sqrt{(K-f^2)\,\nabla\eta^T H\nabla\eta}\,dr\,dz .
\]

This follows by integrating the azimuthal stress divergence by parts and applying Cauchy–Schwarz in the averaged wave variables at each point. It can screen shapes even when the mean azimuthal equation alone admits a twist or a stress realization. In coordinates scaled by length \(\sqrt\lambda\) and velocity factor \(A/\sqrt\lambda\), use the lifted operator \(-\Delta_5+\lambda gY\cdot\nabla_5+AB\cdot\nabla_5+\lambda(1+g)\) on the left and multiply the two nonlinear terms on the right by \(A\).

#### Two incompatible coefficients on an axial ray

The reconstructed angular energy has a simple test before any quadrature. At a fixed cylindrical radius, expand the mean fields for \(z\to+\infty\). A monomial \(r^k z^j(1+r^2+z^2)^{-b}\) is expanded in powers of \(z^{-2}\) after factoring out \(r^k z^{j-2b}\). The needed coefficients are exact rational numbers when the radius is rational. For the frozen order-seven mean take \(r=3/4\). Suppose the wave velocity and its first two derivatives at fixed radius are \(O(z^{-7})\), so that the quadratic wave stresses and the derivatives entering the meridional equation give no contribution through \(z^{-7}\). In particular this condition holds for the original rational waves with their logarithmic phases and for the smooth decaying rational twists above.

The coefficient of \(z^{-3}\) in \(h\) is nonzero, its radial derivative at this radius vanishes, and there is no viscous or nonlinear contribution at this order. Therefore the equation at \(z^{-3}\) forces \(g=1/2\) for any positive squared length. At this dilation the equations at the next two displayed nonzero orders are of the form \(d_j+\lambda b_j+A c_j=0\), where the nonlinear coefficient includes the term \(-\partial_z(f^2)/r^2\). Exact rational arithmetic gives the following decimals for orientation.

| Axial power \(j\) | Viscous coefficient \(d_j\) | Dilation coefficient \(b_j\) | Nonlinear coefficient \(c_j\) |
|---:|---:|---:|---:|
| 5 | \(-0.29536075\) | \(82.31739383\) | \(0.82375094\) |
| 7 | \(-2713.11686942\) | \(-4445.45673751\) | \(321.34775677\) |

For \(\lambda>0\), the first row requires \(A<1\) and the second requires \(A>8\). The sign comparisons are exact. Thus no rescaling of this frozen mean can satisfy the stationary meridional equation with waves having the specified axial decay, regardless of how their shapes and phases change in the interior. This follows from the fixed outer mean and the two necessary axial coefficients. It leaves changes to the mean and lower-order axial wave tails open. [Reproduce the rational coefficient test](verify_axial_tail_variance.py)

The two failed axial coefficients can be repaired by changing the meridional tail while leaving any fixed ball unchanged. Fix the tested rational amplitude and squared length. Add the curls of azimuthal potentials with scalar parts \(c_2 r z(1+|y|^2)^{-2}\), \(c_3 r z(1+|y|^2)^{-3}\), and \(c_4 r^5z(1+|y|^2)^{-4}\). At fixed cylindrical radius their first relevant contributions to \(h\) are \(4c_2 z^{-5}\), \(-6c_3 z^{-7}\), and \(-24c_4r^2z^{-7}\). The first correction changes the power-five residual by \(-4\lambda c_2\). After it is chosen, the last two change the power-seven residual by \(12\lambda c_3+(192+24\lambda r^2)c_4\). The original power-five coefficient is independent of \(r\), and the power-seven coefficient is affine in \(r^2\). This follows by degree counting in the axial expansion. In particular the only possible \(r^4\) term at power seven from the dilation of \(h\) is killed by \(r\partial_r/2-2\). The remaining viscous, dilation and nonlinear terms give degree at most two. The equations are triangular and give rational coefficients near \(23.1935016424,20.8608678738,17.3595164876\), respectively. Direct rational substitution at seven positive radii also gives zero in both coefficients.

Multiplying the potentials by a smooth distant cutoff preserves the axial calculation and exact solenoidality while leaving the velocity unchanged on an arbitrary fixed ball. Their velocities decay at least as fast as \(|y|^{-3}\), so the leading terminal trace is preserved. These additions impose the two axial equations. The other angular tail equations and the full momentum residual require further tests.

The meridional reconstruction also excludes the fixed meridional stress at the original balanced scales even after a sufficiently distant tail repair. On the line \(r=5/12\), integrate from \(z=0\) to infinity. The needed one-dimensional integrals reduce to beta moments in \(1+r^2+z^2\), with \(\sqrt{1+r^2}=13/12\). To avoid expanding dense full-space products, restrict the factors and their radial derivatives to this line before multiplying. Integration by parts leaves boundary values and the axial integrals of \(h\), \(B_rh\), and \(H_{rz}\), so the calculation does not need a pressure field. Rational computation gives total required angular energy \(K\in[-0.040077878448,-0.040077878447]\), which is strictly negative. The necessary azimuthal variance after subtracting the mean swirl square is smaller still. This applies to any changes in the azimuthal wave components that keep the same meridional stress and mean meridional velocity at those scales.

The distant axial repair above changes the reconstructed value at this point by a quantity tending to zero as the cutoff moves out. Along the fixed line, the meridional velocity change is of order at most \(z^{-3}\) with differentiated decay, is absent on a growing initial segment, and contributes an integrable change to the lifted equation. Hence sufficiently distant repairs of the axial coefficients leave the negative angular-energy test in place. Correcting this interior constraint requires changing the meridional velocity or its wave stress on a more substantial region. [Exact line reconstruction](verify_meridional_angular_energy.py)

#### A meridional constraint that eliminates all horizontal wave shapes

When the waves have no axial velocity, \(H\) has only the component \(H_{rr}\). Its contribution to the reconstructed angular energy is \(\partial_r(rH_{rr})\), because \((\operatorname{curl}F_H)_\theta=\partial_z[-\partial_rH_{rr}-H_{rr}/r]\). Provided \(rH_{rr}\) vanishes at the axis and at radial infinity, integration in \(r\) removes that contribution exactly. Thus for every height \(z_0\),

\[
 \int_0^\infty V_\theta(r,z_0)\,dr
 =-\frac1A\int_0^\infty r^2\int_{z_0}^\infty \mathscr L_B h(r,z)\,dz\,dr
   -\int_0^\infty f(r,z_0)^2\,dr \ge 0,
\]

where \(\mathscr L_B\) here denotes the lifted operator in the dimensionless coordinates with \(\lambda\) and \(A\). The identity uses only the given mean and allows every admissible horizontal wave shape. For example, write \(I_h(r,z_0)=\int_{z_0}^\infty h(r,z)\,dz\), and let \(\kappa=\lim_{r\to\infty}r^2 I_h(r,z_0)\). The radial diffusion term integrated against \(r^2\) reduces to \(-\int I_h\,dr\) in the expression for \(\int V_\theta\). The dilation part is \(\lambda/(2A)\) times

\[
 \int_0^\infty [r^2 I_h(r,z_0)-\kappa],dr
       + z_0\int_0^\infty r^2 h(r,z_0)\,dr ,
\]

assuming \(r^3 I_h(r,z_0)-\kappa r\to0\). The latter limit holds for the figure-based mean by its odd axial parity and the radial decay of its rational coefficients. The remaining linear and nonlinear parts use ordinary half-plane integrals and values at height \(z_0\).

For the order-nineteen figure-based mean at amplitude \(40\) and squared length \(440.6444141\), exact evaluation gives the following required integrated variances. A rational height with rational \(\sqrt{1+z_0^2}\) allows one-dimensional tail integrals after integrating in \(r\) first. Substituting \(z=\tan\theta\) reduces them to integer sine and cosine powers. Repeated integration by parts expresses the result as rationals plus rational multiples of \(\pi/2-\arctan z_0\), enclosed by its alternating series. Leading terms in the renormalized integral are combined with their constant axial limits before integration.

| Height | Required integrated angular variance |
|---:|---:|
| \(0\) | \([4387.446058320,4387.446058321]\) |
| \(20/99\) | \([4903.824791466,4903.824791467]\) |
| \(12/35\) | \([2281.011313263,2281.011313264]\) |
| \(5/12\) | \([2562.603429863,2562.603429864]\) |
| \(8/15\) | \([1959.299560264,1959.299560265]\) |
| \(3/4\) | \([-1096.342807611,-1096.342807610]\) |

The last interval excludes the entire horizontal-wave family with this frozen mean at these scales. The order-nineteen mean here comes from our reconstruction of published figures. The paper's numerical fields are separate from this test.

For general meridional wave stress, the integrated correction to the horizontal-wave expression is

\[
 \int_0^\infty H_{zz}(r,z_0)\,dr
 +\partial_{z_0}\int_0^\infty r H_{rz}(r,z_0)\,dr
 -\int_{z_0}^\infty\int_0^\infty H_{rz}(r,z)/r\,dr\,dz .
\]

Indeed the two radial derivative terms in \(r(\operatorname{curl}F_H)_\theta\) integrate by parts after the axial integral, leaving the axial variance and the displayed mixed-stress terms. The boundary terms vanish under the axial regularity and differentiated decay assumptions. At \(z_0=3/4\) in the figure-based test, this combination must exceed \(1096.34\). In particular, a construction in which the radial and axial velocity waves have zero mixed stress must have at least that much integrated axial variance at that height.

There is then a dissipation cost that does not depend on the axial envelope of the added wave. For a vertical velocity coefficient \(w(r,z)\) at azimuthal order \(|m|\ge N\), completing the square on each side of \(z_0\) gives

\[
 \int_{\mathbb R}\left(|\partial_z w|^2+\frac{m^2}{r^2}|w|^2\right)\,dz
 \ge\frac{2|m|}{r}|w(r,z_0)|^2 .
\]

Multiply by cylindrical volume and sum the waves. The averaged vertical dissipation divided by \(\pi^2\) is at least \((4N/\pi)\int H_{zz}(r,z_0)\,dr\). This is a pressure-independent cost for the required axial motion in the zero mixed-stress subclass. [Exact integrated horizontal-wave test](verify_horizontal_wave_variance.py)

#### Independent rescalings of the figure-based horizontal waves

The full frozen figure-based shape has renormalized energy divided by \(\pi^2\) in \([10059.7494378535,10059.7494378536]\), and dissipation in \([328906.9023777518,328906.9023777519]\). Thus its kinetic-balance squared length lies in \([130.7813497382,130.7813497383]\). At this length the meridional equations require amplitude approximately \(37.8315008915\) from the equator and \(9.2796311809\) from height \(3/4\). The two equations cannot hold at any common amplitude.

This exclusion extends to independent constant multipliers of every retained horizontal wave. Write the integrated variance equation at height \(z_0\) as

\[
 A=\frac{d(z_0)+\lambda b(z_0)}{W(z_0)-c(z_0)},
\]

where \(W\) is the actual integrated wave variance and \(d,b,c\) are the three mean coefficients computed above, including the subtraction of the mean swirl square in \(c\). The mean has exact half-turn symmetry, so the coefficients at heights \(3/4\) and \(-3/4\) agree even if the new waves break that symmetry. Average the two height equations. For each original wave the average of its variances at those two heights exceeds its equatorial variance. This comparison is exact and remains valid after weighting the waves by arbitrary independent nonnegative squared amplitudes. Thus the equatorial denominator is strictly smaller than the height-averaged denominator, since \(c(0)>c(3/4)\) and both are negative.

The mean and each conjugate wave pair have positive renormalized energy and dissipation-to-energy ratio greater than \(112/4\). Kinetic balance therefore forces \(\lambda>112\) for every rescaling. On that whole range the equatorial numerator is strictly greater than the positive height numerator, by the signs of the exact affine coefficients. The two required amplitudes cannot agree. This rules out the fixed meridional and azimuthal mean shape with these independently rescaled horizontal wave shapes. [Exact rescaling test](verify_figure_horizontal_rescaling.py)

A vertical wave can satisfy the failed integrated equation at one height without altering the steady azimuthal force. In the upper half-space take the radial component of the complex vector potential to be \(c r^{20}(1+r^2)^{-26}\eta(z)e^{i(19\phi+3\omega s)}\), with a real smooth envelope supported near \(z_0=3/4\), \(\eta(z_0)=1\), and \(\eta'(z_0)=0\). Include its real conjugate and its half-turn image supported in the lower half-space. The velocity has zero radial component and its azimuthal and axial components have a relative phase of \(\pi/2\), giving zero mixed steady torque. The new Fourier pair is orthogonal to the original waves in the joint phase and angular mean. At the selected height the azimuthal component of the new wave is zero. The actual original integrated azimuthal variance there lies in \([8.111432387,8.111432388]\), so matching the integrated meridional equation requires added integrated axial variance in \([1104.454239997,1104.454239999]\). One beta integral sets \(c^2\), and the resulting peak axial speed at that height is about \(89.35071\) in the dimensionless shape coordinates. The construction imposes one integrated meridional equation and preserves the leading trace. The spatial meridional equation and the coupled wave equations remain to be solved.

#### A trial with four meridional moments and the kinetic balance imposed

With zero mixed stress \(H_{rz}\), the second radial moment eliminates the axial variance. Multiply the reconstructed angular-energy equation by \(1/r\) and integrate. The two stress terms give \(\int H_{rr}/r\,dr\) and zero, respectively, by integration by parts. Writing \(K_B\) for the reconstruction using the mean alone, this gives

\[
 \int_0^\infty (f^2+V_\theta-H_{rr})\,\frac{dr}{r}
 = \int_0^\infty K_B\,\frac{dr}{r}.
\]

At height \(z_0\) the latter integral equals

\[
 \frac{-2 I_h(0,z_0)-\int r h_z(r,z_0)\,dr
 -\frac\lambda2\left(\kappa-z_0\int r h(r,z_0)\,dr\right)}{A}
 +\int r B_z(r,z_0)h(r,z_0)\,dr .
\]

The radial diffusion gives the axis value \(-2I_h(0,z_0)\) and the radial transport integrates to a vanishing boundary term. The formula uses the same \(\kappa\) as the preceding meridional constraint. For the figure-based checkpoint at the tested scales, exact integration gives a positive defect of approximately \(188.919234947\) at the equator and \(4042.396658825\) at height \(3/4\) in this weighted equation. The axial-only packet whose envelope has zero derivative at the selected height leaves these defects unchanged.

Add two radial waves at the equator, and one radial and one axial wave at height \(z_*=3/4\). For each radial wave use an axial vector potential with real factor \(a(r)\eta(z)\), where \(a(r)=2^b(r/R)^k(1+(r/R)^2)^{-b}\). Its two contributions per squared amplitude at a plane with \(\eta=1\) are

\[
 S(a)=2\int_0^\infty |a'|^2dr,\qquad
 C(a)=2\int_0^\infty \bigl(|a'|^2-m^2a^2/r^2\bigr)\,\frac{dr}{r}.
\]

Use \(m=19\), with \((k,b,R)=(19,14,1/2)\) for the broader direction and \((801,801,1)\) for the narrower direction. The exact beta integrals give \((S,C)\) about \((55.62146,-4502.95897)\) and \((50.18739,5.04847)\), respectively. Solve the two equatorial equations in their two squared amplitudes, which gives positive effective strengths about \(0.13969060\) and \(87.17527730\), counting both half-turn images. At the upper height the broad radial direction imposes the weighted moment at squared amplitude about \(0.89772007\). After its own azimuthal variance is included, the axial direction requires integrated variance in \([1154.38674274,1154.38674276]\). Its amplitude is set by the same beta integral as above. Each added wave is solenoidal, has zero mean azimuthal torque, and gives no mixed meridional stress in the joint average.

For the equatorial width \(a_0\), use the envelope \((1-z^2/z_*^2)^2(1+z^2/a_0^2)^{-24}\). For each upper width \(a_*\), use

\[
 \frac{z^2(z+z_*)^2}{4z_*^4}
 \left(1-\frac{3(z-z_*)}{z_*}\right)
 \left(1+\frac{(z-z_*)^2}{a_*^2}\right)^{-24} .
\]

These envelopes have value one and derivative zero at their selected height and vanish to second order at the other test heights. Include the half-turn images and give the four added wave types distinct temporal indices \(9,17,25,33\) with angular order \(19\). The indices preserve the half-step symmetry and make the additions orthogonal to the original shapes and to each other in the averaged energy. They also ensure that phase-averaged cubic interactions involving new waves can only pair a wave with its conjugate and the stationary mean. Two old temporal frequencies cannot add to a new one, differences between new frequencies exceed all old ones, and three angular orders of magnitude \(19\) do not sum to zero.

Set the upper radial and axial widths to \(1/5\) and \(9/20\). The root of the kinetic mismatch \(4D-\lambda E\) for the equatorial width is bracketed by \([0.08785456568,0.08785457276]\) at the fixed \(\lambda=440.6444141\). The exact separable integrals give a strictly positive mismatch above \(0.0135\) at the lower tested endpoint, and a strictly negative mismatch below \(-0.0509\) at the upper endpoint. Continuity therefore gives a width at which the kinetic balance and the four meridional moments hold together. All additions are rapidly decaying and leave the leading trace. The cubic enstrophy balance and the full momentum residual are independent remaining tests. [Exact kinetic bracket](verify_figure_augmented_kinetic.py)

#### Replacing the narrow equatorial wave

Keep the broad equatorial radial wave and replace the narrow one with the radial potential \(r^{20}(1+r^2)^{-26}z\eta_0(z)\), where \(\eta_0\) is the even equatorial envelope above. Its axial velocity vanishes at the equator, while its azimuthal velocity has radial shape \(r^{20}(1+r^2)^{-26}\) there. Thus the new direction has two strictly positive equatorial moment coefficients. The broad wave has positive unweighted and negative weighted coefficient. The two equations again give positive squared amplitudes, approximately \(1.24689157\) for the broad equatorial wave and \(1868.23393\cdot2^{52}\) for the new equatorial wave, counting their half-turn images.

Set the broad equatorial width to \(1/5\) and retain both upper widths. Exact integration gives opposite kinetic mismatches at the endpoints of \([0.38357973098754883,0.38358020782470703]\) for the new equatorial width. Over this interval, separation of the cylindrical vector Laplacian bounds the added integral of \(|\Delta U|^2\), divided by \(\pi^2\), between \(1.32758292241\cdot10^9\) and \(1.32759746542\cdot10^9\). The corresponding narrow-wave construction adds over \(5.08504\cdot10^9\). Numerical quadrature at order 16 in each integration panel estimates the broader construction's added vortex-stretching production times \(A\) at \(6.6021817471\cdot10^8\). This last number is a sample and the kinetic width is enclosed exactly. [Exact broader profile estimates](verify_figure_broader_moments.py)

#### Mixed stress of waves away from the test planes

For an added azimuthal wave supported away from a test plane \(z=z_0\), let \(J(r)=\int_{z_0}^\infty H_{rz}(r,z)\,dz\). In the pressure-free reconstruction its contribution to \(K\) on that plane is \(r\partial_r(\partial_r+1/r)J\). All plane boundary terms vanish. The weighted integral against \(dr/r\) vanishes by radial integration by parts. The unweighted integral against \(dr\) gives \(-\int J(r)\,dr/r\). Thus a compact wave avoiding both test planes preserves the two weighted moments, and only preserves both unweighted moments if its mixed stress satisfies the associated tail integrals. A horizontal wave or a wave with zero radial velocity satisfies the condition identically. For a wave supported between the two planes the only extra scalar to impose is \(\int H_{rz}\,dr\,dz/r=0\) over the upper support.

For a mode with complex vector potential \(C\,a(r)g(z)e^{i(m\phi+n\theta+k_r(r-r_0)+k_z(z-z_0))}\), with real constant cylindrical components \(C=(C_r,C_\theta,C_z)\) and real compact envelopes, the mixed integral is

\[
 2\left(\int g^2\,dz\right)\int \frac{a^2}{r}
   (mC_z/r-C_\theta k_z)(C_\theta k_r-mC_r/r)\,dr.
\]

Here the real velocity includes its Fourier conjugate. The other contribution integrates to zero because \(\int gg'\,dz=0\). This formula also holds for smooth compact approximations to polynomial envelopes and allows the moment to be imposed independently of any numerical production calculation.

#### A scalar repair using waves with opposite mixed stress

For each added wave denote its kinetic and enstrophy differences by \(K_v=4D_v-\lambda E_v\) and \(Q_v=AP_v-D_{2,v}-\lambda D_v/4\), with all complete integrals divided by \(\pi^2\). Here \(P_v\) includes the three mean–wave–wave terms in vortex stretching. The temporal indices \(101,201,401,801\) can be assigned to the new directions, taking azimuthal orders \(\pm19\) with the same half-turn and half-step rules. The temporal indices of the current trial have magnitude at most \(33\). No one added temporal frequency is a sum of two old frequencies, and no difference of two distinct added frequencies has magnitude at most \(33\). Three added waves cannot have total azimuthal order zero. Thus the increments of the scalar balances and tested mean moments are exactly linear in the squared amplitudes of the added directions.

Two compact directions can produce a strictly positive pair \((K_+,Q_+)\) if \(K_v,Q_v>0\) for both and their upper mixed integrals have opposite signs. Take their squared amplitudes proportional to the magnitudes of the other direction's mixed integral. Both positive directions then combine to give zero upper mixed integral, hence they preserve all four meridional tests. For the two boxes in `verify_figure_stretching_packet.py`, the mixed signs follow immediately from the displayed formula. Both supports lie strictly between the tests. The lower wave has \(k_r=k_z=0\) and \(C_rC_z>0\), giving a negative mixed integral. The upper wave has \(C_r,C_\theta,k_z>0\) and \(C_z,k_r<0\), giving a positive one. The profiles for the numerical quadratures use \((1-t^2)^4\) in each coordinate box, extended by zero. The potentials are \(H^3\) in space, and their curls are \(H^2\). Smooth each envelope separately inside the remaining margin to the test planes and the axis. The two strict mixed signs persist exactly by the same formula, and strict kinetic and enstrophy signs persist by continuity in \(H^2\) of the curls. The figure-based checkpoint is used only for the prescribed stationary mean in the production pairing.

Rational intervals give the following unreflected packet integrals. The half-turn doubles each scalar contribution. The quadrature encloses all nodes and weights of the 34-point Gauss–Legendre rule, giving degree 67 in each coordinate. A Cauchy bound on the analytic continuation of the factored integrands to the product of two Bernstein ellipses gives a geometric tail for the tensor Chebyshev truncation. The verifier adds that error after integrating the degree-exact part. The Gauss–Legendre starting guesses are used only to locate the roots, whose brackets are checked with rational arithmetic. [Exact sign verification](verify_figure_stretching_packet.py)

| Wave | Kinetic increment \(K_v\) | Enstrophy increment \(Q_v\) |
|---|---:|---:|
| Lower | \([87510.4015,87510.4016]\) | \([128246768.8193,128274426.6585]\) |
| Upper | \([139657.9680,139657.9681]\) | \([345472630.6463,345579708.2512]\) |

For a compact horizontal wave supported in a distant annulus lying above both test planes, scale from a fixed shape by \(v_R(y)=v(y/R)\) and include the reflected partner. The wave has no mixed stress and vanishes at both planes. It has \(E_R\asymp R^3\), \(D_R\asymp R\) and \(D_{2,R}\asymp R^{-1}\). All three production terms are \(O(R^{-1})\), since the mean gradient on its support is \(O(R^{-2})\). Therefore this direction gives \(K_-<0\), \(Q_-<0\) and \(Q_-/K_-\to0^+\). A second compact horizontal direction, using a fixed off-plane support and a large radial phase frequency \(k\) on its axial potential, instead gives \(E_v=O(k^2)\), \(D_v\asymp k^4\), \(D_{2,v}\asymp k^6\), and \(P_v=O(k^4)\). It gives \(K_v>0\) and \(Q_v<0\). It also has zero mixed stress.

Given a kinetic-balanced four-moment trial with enstrophy defect \(Q_0<0\), the positive pair and a sufficiently distant negative direction restore both scalar equations by choosing their squared strengths

\[
 x=\frac{-Q_0}{Q_+-K_+(Q_-/K_-)},\qquad y=-xK_+/K_-.
\]

Both are positive. For \(Q_0>0\), use the high-frequency negative enstrophy direction in place of the positive pair, which again gives positive \(x,y\). If \(Q_0=0\), the trial already meets the scalar conditions. This gives a smooth trial at the stated amplitude and squared length obeying six necessary projections. The compact construction uses only the moment equations and the two scalar balances.

#### Entire spatial corrections for the same six tests

Compact support is dispensable in the scalar repair. For each compact radial potential component, absorb the radial phase into its radial factor \(A_i(r)\). Divide \(A_r,A_\theta\) by \(r^{m+1}\) and \(A_z\) by \(r^m\), and change variables to \(x=r^2\). Extend the resulting smooth compact functions by zero across \(x=0\). Convolve them in \(x\) with a Gaussian of small width and then restore the radial powers. The products with \(e^{im\phi}e_r,e^{im\phi}e_\theta,e^{im\phi}e_z\) are entire Cartesian functions because these restored monomials are polynomials. The potentials converge in \(H^3\) with any fixed polynomial spatial weight. On the original annulus this is ordinary smooth mollification. At the axis and radial infinity the factors and all needed derivatives tend to zero by the Gaussian tail bound. For the vertical envelope first divide the compact smooth envelope by \(z^2(z^2-z_*^2)^2\), convolve the quotient, and restore that polynomial. This preserves the zero value and zero first derivative at the three test planes. Keep the axial phase \(e^{ik_z(z-z_0)}\).

For these separable entire potentials the mixed tail after adding the half-turn partner has the form \(S T_a(g)\) at the plane \(z=a\), where \(S\) depends only on the radial factors and \(k_z\), and

\[
 T_a(g)=\int_a^\infty g(z)^2\,dz-\int_{-\infty}^{-a}g(z)^2\,dz.
\]

Indeed the product of radial and vertical velocity coefficients is a sum of terms proportional to \(g^2\) and \(gg'\), and the latter integrate to zero because \(g\) vanishes at the tested planes. The reflected partner contributes the second integral with a negative sign. The two radial coefficients \(S\) continue to have opposite signs. The approximate envelopes of the two positive directions have \(T_0(g)>0\), while \(T_{z_*}(g)/T_0(g)\to0\) in the compact limit.

To match those two ratios exactly, take an entire real envelope \(\chi\) with the same plane zeros, approximating a smooth compact function supported above \(z_*\), so \(T_{z_*}(\chi)>0\). In whichever direction starts with the smaller ratio, vary \(g\) by \(g+\epsilon\chi\). At a fixed sufficiently small positive \(\epsilon\), the limiting numerator in the compact limit is \(\epsilon^2 T_{z_*}(\chi)>0\), since the original compact envelope vanishes on both tails. The denominator remains positive. Choose the approximation close enough that the updated ratio exceeds the other original ratio. Continuity in \(\epsilon\) provides exact equality. The directions keep their strict scalar signs by the \(H^2\) continuity of the velocity pairings. Weight them to cancel \(S T_0\). The equal ratio then cancels \(S T_{z_*}\) as well. Each horizontal negative direction can be approximated with only an axial potential component and the same plane zeros, keeping its mixed stress identically zero. Thus the scalar repair can use entire corrections decaying faster than any power on real space. The full momentum equation remains to be imposed.

#### The nonstationary equations exclude independent rescaling after the scalar repair

The four-moment waves have temporal indices of magnitudes \(9,17,25,33\). The waves repairing the global balances use \(101,201,401,801\). Every one of these magnitudes exceeds three, every difference between distinct magnitudes exceeds three, and pairing a new wave with an original harmonic cannot produce an index of magnitude one, two, or three. Equal new magnitudes can give temporal index zero or twice the magnitude. Hence all original nonstationary momentum and vorticity equations in the retained sectors are unchanged by these additions, even though their mean and global averaged equations change.

Take the curl of the dimensionless residual to remove pressure. In sector \((m,n)\) its linear columns are \(-\Delta_{m}\Omega\), \(\Omega+(r\partial_r+z\partial_z)\Omega/2\), and \(in\Omega\), with coefficients \(1,\lambda,\lambda\omega_t\). Here \(\omega_t\) may vary independently of the original fixed spatial chirp. The nonlinear column from an ordered pair of sectors is \((U_1\cdot\nabla)\Omega_2-(\Omega_1\cdot\nabla)U_2\). Angular derivatives are applied to Cartesian vector values, which gives the cylindrical basis terms in the implementation. The common spatial chirp factors out of every term in each sector because the temporal indices add.

Allow separate real scales on the steady meridional and azimuthal means. Also allow arbitrary independent complex constants on the three original positive temporal wave harmonics within either azimuthal chirality, with conjugates at negative temporal indices. If the first harmonic in the chosen chirality is nonzero, divide its sector equation by its own complex multiplier. The only other wave pairs that contribute are \((38,2)+(-19,-1)\) and \((57,3)+(-38,-2)\) in the positive chirality, together with the reversed pairs. Each pair gives a complex coefficient, which enlarges the real span by at most two columns. The three linear columns, two mean interaction columns, and four real columns from the two wave products give a matrix with nine columns. A zero residual would express its diffusion column by the other eight. If the first harmonic vanishes, take the first remaining harmonic. In sectors \((38,2)\) and \((57,3)\) the interactions among the original waves require the first harmonic, so only the three linear columns and the two mean columns are needed. Pair selection is the same under reflection for the other chirality.

At \((r,z)=(10/23,10/23),(32/59,16/59)\), the square roots of \(1+r^2+z^2\) are rational. The differentiated coefficient envelopes and their curl can therefore be evaluated exactly. The nine-column matrix has rank nine on the twelve real observations. The two five-column matrices have rank five. The approximate determinants of the checked minors are \(-5.2096284\cdot10^{-30},2.1261727\cdot10^{-22},-3.2548819\cdot10^{-52}\), with nonzero signs verified by rational elimination. At the original scales the axial real component in the fundamental curl is about \(20081.34\) at the first point. Hence keeping any of the original nonstationary shapes nonzero rules out satisfying the exact momentum equation through these constant rescalings or through the spectrally separated scalar repairs. Changing the shapes or allowing nonlinear interactions into the original frequencies can change this test. [Exact curl rank test](verify_figure_fundamental_curl.py)

The same minors give quantitative pointwise floors. For a selected square matrix \(M\), the first row of \(M^{-1}\) pairs with the normalized residual to give one, because the diffusion coefficient is one. Thus the largest absolute real entry of the normalized residual in the selected rows is at least \(|\det M|/\sum_i|\operatorname{cof}_{i1}(M)|\). Exact cofactor arithmetic gives lower bounds greater than \(0.1893\), \(8.90\cdot10^{-6}\), and \(5.05\cdot10^{-12}\) for the first, second and third cases. Restoring the phase factors preserves the complex norm of the sector at each point. Hence its norm at one of the tested points is at least the corresponding floor times the modulus of the first retained coefficient.

#### Local resonant corrections to the retained wave equations

The nonstationary curl obstructions above can be canceled on prescribed meridional patches by allowing selected frequency interactions. Fix an off-axis rectangle lying strictly between the two test heights. For a target sector \((m,j)=(19j,j)\), \(j=1,2,3\), introduce an axisymmetric mode at a large even temporal index \(N_j\) whose velocity is \(e_z\) on a neighborhood of the rectangle. This is the curl of an azimuthal vector potential equal to \(r/2\) there, multiplied by a cutoff before taking the curl. Introduce another mode at \((m,N_j+j)\) with amplitude field \(V\). Include conjugates and half-turn images. The temporal indices preserve the half-step symmetry. Separate the three pairs from one another and from all earlier indices by gaps exceeding six.

On the rectangle, the contribution of these two modes to the target curl of convection is \(\partial_z\operatorname{curl}V\), from the companion paired with the conjugate of the constant axisymmetric velocity. The conjugate axisymmetric vorticity and the derivative of its velocity are zero there. The other frequency interactions are outside the retained sectors. Let \(R\) be the existing complex momentum residual in the target sector, with the pressure omitted. Locally choose a solenoidal field \(W\) with \(\operatorname{curl}W=-\operatorname{curl}R/A\), for example by projecting \(-R/A\) with a local Poisson solve on a slightly larger patch. Define \(V\) as a vertical primitive of \(W\). Its divergence is independent of \(z\), and the restriction at the integration height can be set to zero by adding a \(z\)-independent azimuthal component. This correction is obtained by dividing the unwanted divergence by \(im/r\). Then \(V\) is solenoidal and \(A\partial_z\operatorname{curl}V=-\operatorname{curl}R\). Use the local vector potential with radial and axial components \(-rV_z/(im)\) and \(rV_r/(im)\), respectively, to cut off \(V\) outside a larger rectangle while retaining exact divergence freedom. Reflection supplies the same cancellation on the reflected patch.

With the additions supported strictly between the two heights, only the equatorial mixed integral can change among the four meridional tests. A wave with the opposite mixed sign, chosen from the two earlier packets and placed at a further separated temporal index, cancels that change by a positive squared amplitude. The remaining scalar defects can be arbitrary. The three earlier zero-mixed-stress directions span all of \(\mathbb R^2\) as a positive cone in \((K,Q)\). The positive pair and the high radial frequency direction have \(K>0\) and opposite \(Q\) signs. The negative of the distant direction lies strictly between their slopes for sufficiently large distance, giving a positive linear dependence of the three directions. A sufficiently large multiple of that dependence turns any real coefficients for a prescribed correction into nonnegative ones. Thus the six scalar tests can be restored while retaining the local curl cancellations. Use temporal indices far enough beyond the resonant channels that these scalar corrections preserve all three local cancellations.

These compact fields leave additional high-frequency equations and the exterior of the original equations. In a bounded exact profile an arbitrarily remote pair has exponentially small influence on the fixed low modes, even when its frequencies resonate. This follows by placing the derivatives on compact tests and applying the exact Fourier envelope. [High-frequency influence bound](WeightedVelocityCertificate.md#uniform-analyticity-in-adjusted-phase-and-axial-angle)
