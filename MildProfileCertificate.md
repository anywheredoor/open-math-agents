# A sufficient certificate using the mild equation

A nonzero periodic fixed point of the mild similarity equation below would give the profile needed for unforced whole-space breakdown. The period can be determined by a scalar sign change, with contraction estimates at fixed periods. This gives a sufficient test that can be applied to an independently computed candidate and can also be tested against the authors' candidate if its data become available. The estimates here are mathematical implications. No candidate has been validated by them. [Alpöge–Buckmaster, Theorem 1.1](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

## Bounded bilinear operator

Work at viscosity one. Write \(X=C(\mathbb R/\mathbb Z;\dot H^1_\sigma(\mathbb R^3))\), with the supremum of the \(L^2\) norm of the spatial gradient and with the \(L^6\) representative of each homogeneous Sobolev field. Here \(\sigma\) denotes divergence-free fields. For \(S>0\), let

\[
\begin{aligned}
\mathcal B_S(U,V)(\theta)={}&-\int_0^\infty e^v e^{(e^v-1)\Delta}\mathbb P\,
d_{e^{-v/2}}\bigl((U\cdot\nabla)V\bigr)(\theta-v/S)\,dv,\\
d_\mu f(x)={}&\mu^3 f(\mu x),
\end{aligned}
\tag{1}
\]

where \(\mathbb P\) is the Leray projector. The gradient bound for the heat kernel \(G_t\) is
\(\|\nabla e^{t\Delta}\mathbb P f\|_2\le t^{-3/4}\|\nabla G_1\|_{6/5}\|f\|_{3/2}\), by Young's inequality and the \(L^2\) norm of the projector. The product estimate \(\|(U\cdot\nabla)V\|_{3/2}\le C_{\mathrm{Sob}}\|\nabla U\|_2\|\nabla V\|_2\) and \(\|d_\mu f\|_{3/2}=\mu\|f\|_{3/2}\) now give

\[
\|\mathcal B_S(U,V)\|_X\le K\|U\|_X\|V\|_X,\qquad
K=C_{\mathrm{Sob}}\|\nabla G_1\|_{6/5}\,\mathrm B(1/4,1/4).
\tag{2}
\]

Indeed the integral of \(g(v)=e^{v/2}(e^v-1)^{-3/4}\) over \((0,\infty)\) is \(\mathrm B(1/4,1/4)\). For a quadrature restricted to \([\varepsilon,V_0]\), the discarded kernel integrals are bounded by \(4e^{\varepsilon/2}\varepsilon^{1/4}\) near zero and \(4(1-e^{-V_0})^{-3/4}e^{-V_0/4}\) at infinity. The same bounds apply uniformly at all periods. For fixed \(U,V\in X\), \(\mathcal B_S(U,V)\) is continuous in \(S>0\) as an \(X\)-valued function. The integrand at each \(v\) is continuous uniformly in \(\theta\) by uniform continuity on the phase circle, and the integrable envelope \(g(v)\) gives dominated convergence. This is continuity for fixed inputs. It supplies no uniform bound on period variation for arbitrary unit vectors in \(X\).

## From a fixed point to Clay breakdown

Set \(F_S(W)=W-\mathcal B_S(W,W)\). If \(F_S(W)=0\), then

\[
u(t,x)=(-t)^{-1/2}W\!\left(-\log(-t)/S,x/\sqrt{-t}\right),\qquad t<0,
\]

satisfies the mild unforced equation with the integral from \(-\infty\). At \(t=-1\), the substitution \(\tau=-e^v\) gives (1). At general \(t<0\), parabolic scaling gives the same identity at the corresponding phase. Splitting the integral at any earlier finite time and using the heat semigroup gives the usual mild initial-value identity. Conversely, taking the initial time to \(-\infty\) in the mild equation for an admissible profile gives (1), since \(\|u(t)\|_{\dot H^1}\le(-t)^{-1/4}\|W\|_X\) and the heat evolution is a contraction in \(\dot H^1\).

The field \(u\) lies in \(C(( -\infty,0);L^6)\). Local mild regularity for \(L^6\) data yields a smooth solution with its usual pressure at each negative time. Chae–Wolf's decay theorem applies at \(p=6\), since the phase periodicity makes \(u\) backward discretely self-similar with factor \(e^{S/2}\). This gives the velocity decay required by Alpöge–Buckmaster, whose Remark 1.2 supplies the gradient decay. A nonzero fixed point therefore gives the premise of their Theorem 1.1. [Kato, strong \(L^p\) solutions](https://doi.org/10.1007/BF01174182) · [Chae–Wolf, Theorem 1.1](https://arxiv.org/abs/1610.09464) · [Alpöge–Buckmaster, Theorem 1.1 and Remark 1.2](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

## A contraction and period bracket

Use a center \(a\in X\) and a closed interval \(I=[S_-,S_+]\subset(0,\infty)\). Impose a phase condition by seeking \(W=a+z\) with \(z\in Z=\ker\ell\) for a nonzero bounded functional \(\ell\in X^*\). Pick a bounded functional \(\eta\in X^*\) and \(e\in X\) with \(\eta(e)=1\). Let \(Qf=f-e\eta(f)\) project onto \(Y=\ker\eta\), and let \(L:Y\to Z\) be bounded and injective. The two functionals serve different roles. The first fixes the time phase. The second retains one residual component to solve for the period. Define

\[
\begin{aligned}
Y_0 &=\sup_{S\in I}\|LQF_S(a)\|,\\
\alpha &=\sup_{S\in I}\|I_Z-LQDF_S(a)|_Z\|,\\
\beta &= K\|LQ\|.
\end{aligned}
\]

Suppose a radius \(R>0\) satisfies

\[
Y_0+\alpha R+\beta R^2\le R,\qquad \alpha+2\beta R<1,\qquad \|a\|_X>R.
\tag{3}
\]

The map \(z\mapsto z-LQ F_S(a+z)\) carries the closed radius-\(R\) ball in \(Z\) to itself by its exact quadratic expansion, and its Lipschitz constant on the ball is at most \(\alpha+2\beta R\). It has a unique fixed point \(z(S)\) there. Injectivity of \(L\) gives \(QF_S(a+z(S))=0\). The common contraction bound and continuity at each fixed \(z\) give a continuous branch in \(S\). In detail, the distance between the fixed points at periods \(S,T\) is at most the difference of the two contraction maps evaluated at \(z(T)\), divided by \(1-\alpha-2\beta R\). In particular the residual \(\eta F_S(a+z(S))\) is continuous.

For the scalar bracket it suffices to verify opposite signs of \(\eta F_S(a)\) at \(S=S_-,S_+\) with magnitudes strictly larger than

\[
\|\eta DF_S(a)|_Z\|R+\|\eta\| K R^2
\tag{4}
\]

at each respective endpoint. The quadratic expansion bounds the change in the scalar residual over the ball by (4), so the signs hold at the projected roots. An intermediate period then solves the scalar equation and gives \(F_S(a+z(S))=0\). The last bound in (3) excludes the zero fixed point.

The operator defect in (3) is an estimate on the full phase slice, including the time and spatial modes outside any numerical discretization. A finite matrix inverse alone gives no enclosure for it. The endpoint signs must also be verified for the projected branch via (4) or sharper certified bounds. These requirements, together with a reproducible candidate, are the next numerical inputs needed to apply this sufficient condition.

## Bounding the part outside a finite discretization

The linearization \(T_S z=\mathcal B_S(a,z)+\mathcal B_S(z,a)\) admits finite-rank approximations in operator norm, uniformly for \(S\in I\). This gives a way to bound the contribution of the omitted modes in (3). It avoids assuming that a Fourier truncation captures the neutral time-translation direction.

1. Cut off the center to \(a_R\) supported in \(B_{2R}\), then restrict the \(v\)-integral to \([\varepsilon,V_0]\). By (2) the error from the center cutoff is at most \(2K\|a-a_R\|_X\). It tends to zero uniformly in phase by compactness of the image of \(a\) in \(\dot H^1\) and boundedness of spatial cutoffs on that space. For a center satisfying \(|a|\le C/(1+|y|)\) and \(|\nabla a|\le C/(1+|y|)^2\), it is \(O(R^{-1/2})\). The discarded \(v\)-intervals have operator error at most \(2C_{\mathrm{Sob}}\|a_R\|_X\|\nabla G_1\|_{6/5}\) times the two tail integrals bounded after (2). The cutoff center need not be divergence-free for these estimates, since the linearized expression is projected at the output.
2. On the compact \(v\)-interval, write the operator acting on the spatial source \(f\) as

   \[
   \mathcal K(v)f(x)=e^v\int_{B_{2R}}\mathcal O_{e^v-1}(x-e^{v/2}y)f(y)\,dy,
   \]

   where \(\mathcal O_t\) is the kernel of \(e^{t\Delta}\mathbb P\). Replacing \(y\) in the kernel by a representative of its cell, within distance \(h\), gives a finite-rank operator. The error from \(L^{3/2}(B_{2R})\) to \(\dot H^1\) is at most

   \[
   e^{3v/2}h\,|B_{2R}|^{1/3}\|\nabla^2\mathcal O_{e^v-1}\|_2.
   \]

   This follows from the \(L^2\) translation estimate for \(\nabla\mathcal O_t\) and Hölder on the source ball. Partitioning the \(v\)-interval and sampling \(\mathcal K\) in each subinterval also has an operator norm bound. For \(\tau=e^v-1\), a bound on the norm of its derivative is

   \[
   e^v|B_{2R}|^{1/3}\left(\|\nabla\mathcal O_\tau\|_2
     +e^v\|\partial_\tau\nabla\mathcal O_\tau\|_2
     +Re^{v/2}\|\nabla^2\mathcal O_\tau\|_2\right).
   \]

   The derivative follows by differentiating the factor, the heat time and the translation. The norms are finite Gaussian integrals by Plancherel. To turn either error into a bound on \(T_S\), integrate it over the \(v\)-interval and multiply by \(2C_{\mathrm{Sob}}\|a_R\|_X\), the bound on the localized source for \(\|z\|_X\le1\).
3. Each constant finite-rank sample \(A_j\) on a \(v\)-interval \([p_j,q_j]\) produces terms of the form \(S A_j\int_{p_j/S}^{q_j/S}f(\theta-w)\,dw\), where \(f=(a_R\cdot\nabla)z+(z\cdot\nabla)a_R\). This output is Lipschitz in \(\theta\) with constant at most \(2S_+\|A_j\|\|f\|_{C_\theta L^{3/2}}\). Interpolating it piecewise linearly on a periodic phase mesh of maximum spacing \(d\) adds at most \(d\) times that Lipschitz constant. The interpolated result has finite rank in both space and phase. Its coefficients vary continuously in operator norm with \(S\), because the integration limits and the prefactor vary continuously and the input is uniformly bounded. All approximation errors are uniform in \(S\), so \(T_S\) is norm-continuous on \(I\) as well.

For example, if \(\ell(e)\ne0\), then \(Q|_Z\) has bounded inverse \(y\mapsto y-e\ell(y)/\ell(e)\) on \(Y\). An approximate inverse \(L\) can start with this map and add a finite-rank correction. In that case \(I_Z-LQ|_Z\) has finite rank. On writing \(DF_S(a)=I-T_S\), the finite-rank part of \(I_Z-LQDF_S(a)|_Z\) can be bounded separately from the explicit approximation error for \(T_S\) multiplied by \(\|LQ\|\). This supplies the terms to certify \(\alpha\) without assuming smallness of the omitted modes. It does not establish that the resulting \(\alpha\) is below one for an actual candidate.
