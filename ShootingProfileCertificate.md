# A multiple-shooting certificate for an unforced periodic profile

The unforced similarity equation can be validated by matching short solution segments around one period. The estimates below use a candidate path, an enclosure of its differential residual on each segment, and an inverse bound for the linear matching equations. The force is zero in each exact segment. A nonzero matched orbit in the gradient space supplies the mild profile in the whole-space breakdown implication. [Mild profile and breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

## Verification on a short segment

Work at viscosity one on \(H=\dot H^1_\sigma(\mathbb R^3)\) with norm \(\|\nabla v\|_2\) and the \(L^6\) representative. Denote the free similarity semigroup by \(\mathsf S(t)\), with generator \(L_0=\Delta-y\cdot\nabla/2-1/2\). Explicitly,

\[
\mathsf S(t)f(y)=e^{-t/2}\bigl[e^{(1-e^{-t})\Delta}f\bigr](e^{-t/2}y),\qquad
\|\mathsf S(t)\|_{H\to H}\le e^{-t/4}.
\]

For \(u,v\in C([0,h];H)\), set

\[
\mathcal B_h(u,v)(t)=-\int_0^t \mathsf S(t-s)\mathbb P[(u\cdot\nabla)v](s)\,ds .
\]

Write \(C_{\rm Sob}\) for the constant in \(\|v\|_6\le C_{\rm Sob}\|v\|_H\). Young's inequality yields the bound \(K_h\|u\|\|v\|\) in the supremum gradient norm, where

\[
K_h=C_{\rm Sob}\|\nabla G_1\|_{6/5}\int_0^h
              e^{-t/4}(1-e^{-t})^{-3/4}\,dt
\le 4C_{\rm Sob}\|\nabla G_1\|_{6/5}e^{3h/4}h^{1/4}.
\]

For a smooth candidate segment \(a:[0,h]\to H\), bound its linearized integral \(L_a z=\mathcal B_h(a,z)+\mathcal B_h(z,a)\) using the \(L^2\) source norm. With \(M_a=\sup_t(\|a(t)\|_\infty+C_{\rm Sob}\|\nabla a(t)\|_3)\), the gradient heat multiplier gives

\[
\|L_a\|\le\chi_a,\qquad
\chi_a=M_a\int_0^h
\frac{e^{-t/4}}{\sqrt{2e(1-e^{-t})}}\,dt
\le \sqrt{2/e}\,M_a e^{h/2}\sqrt h .
\]

The estimates use \(\|\nabla e^{\tau\Delta}\mathbb P\|_{2\to2}\le(2e\tau)^{-1/2}\) and \(1-e^{-t}\ge t e^{-h}\) on \([0,h]\). This use of the center's extra spatial regularity gives a \(\sqrt h\) bound for the linear part.

Set \(c=a(0)\) and \(D(t)=a(t)-\mathsf S(t)c-\mathcal B_h(a,a)(t)\). An explicit differential residual estimate is available whenever the unprojected residual \(R=a_t-L_0 a+(a\cdot\nabla)a\) belongs to the full gradient space and the segment satisfies Duhamel's formula with this residual. In that case

\[
\|D(t)\|_H\le\int_0^t e^{-(t-s)/4}\|\operatorname{curl}R(s)\|_2\,ds.
\tag{1}
\]

Indeed \(\mathbb P R\) is the residual in the projected equation, and \(\|\mathbb P R\|_H=\|\operatorname{curl}R\|_2\) by the Fourier projector identity. No pressure approximation enters (1). An upper bound \(\delta\) on \(\|D\|\) can also be obtained directly from the mild expression.

Fix a node radius \(r>0\) and a segment radius \(b>0\). For each initial correction \(\|x\|_H\le r\), the equation for an exact segment \(a+z\) is

\[
z=\mathsf S(\cdot)x-D+L_a z+\mathcal B_h(z,z).
\]

If

\[
r+\delta+\chi_a b+K_h b^2\le b,\qquad q=\chi_a+2K_h b<1 ,
\tag{2}
\]

this map contracts on the closed radius-\(b\) ball of \(C([0,h];H)\). Its fixed point satisfies \(z(0)=x\) and solves the unforced mild equation there. The same estimate for two initial corrections gives \(\|z(x)-z(x')\|\le\|x-x'\|_H/(1-q)\). Define a linear solution operator, a constant correction, and the nonlinear remainder by

\[
\mathcal W x=(I-L_a)^{-1}\mathsf S(\cdot)x,\qquad
d=-(I-L_a)^{-1}D,\qquad z(x)=\mathcal W x+d+E(x).
\]

Then \(E(x)=(I-L_a)^{-1}\mathcal B_h(z(x),z(x))\) obeys

\[
\|E(x)\|\le \frac{K_h b^2}{1-\chi_a},\qquad
\|E(x)-E(x')\|\le
\frac{2K_h b}{(1-\chi_a)(1-q)}\,\|x-x'\|_H .
\tag{3}
\]

All these bounds concern the full spatial equation on this segment.

## Matching the segments and validating the period

Let the period \(S\) range in \(I=[S_-,S_+]\subset(0,\infty)\). Choose fixed positive fractions \(\beta_j\) summing to one and durations \(h_j(S)=\beta_j S\) for \(j=0,\ldots,J-1\). Give each segment as a fixed continuous path in rescaled time \(t/h_j(S)\), so the initial center \(c_j\) is independent of \(S\). Assume (2) holds uniformly on \(I\) with common node radius \(r\) and possibly segment-specific radii \(b_j\). Work in \(X=H^J\) with its maximum norm and interpret indices cyclically.

Use the segment decompositions above. The exact matching residual is \(F_S(x)=p_S+A_S x-N_S(x)\), where

\[
\begin{aligned}
(p_S)_j &=c_j-a_{j-1}(h_{j-1})-d_{j-1}(h_{j-1}),\\
(A_S x)_j &=x_j-(\mathcal W_{j-1}x_{j-1})(h_{j-1}),\\
(N_S(x))_j &=E_{j-1}(x_{j-1})(h_{j-1}).
\end{aligned}
\]

Let \(B_0\) and \(B_1\) bound respectively the supremum of \(\|N_S\|\) on the node ball and its Lipschitz constant there, uniformly in \(S\). These are the maxima of the two constants in (3) over segments and periods. The matching residual is continuous in \((S,x)\). In fact, each exact endpoint comes from the unforced mild flow starting at \(c_j+x_j\), which exists up to \(\beta_j S_+\) by the local check at \(S_+\), is continuous in time, and agrees on common time intervals by local uniqueness. Local uniqueness in \(C_t H\) follows by taking short subintervals on which the two solution norms times \(K_h\) have sum below one.

Choose a nonzero phase functional \(\ell\in X^*\) and \(Z=\ker\ell\). Choose \(\eta\in X^*\) and \(e\in X\) with \(\eta(e)=1\), and set \(Qf=f-e\eta(f)\). Let \(L_S:\ker\eta\to Z\) be uniformly bounded, injective, and strongly continuous in \(S\). Suppose the bounds

\[
Y\ge\sup_S\|L_S Qp_S\|,\qquad
\alpha\ge\sup_S\|I_Z-L_S Q A_S|_Z\|,\qquad
M\ge\sup_S\|L_S Q\|
\]

satisfy

\[
Y+\alpha r+M B_0\le r,\qquad \alpha+M B_1<1 .
\tag{4}
\]

The map \(x\mapsto x-L_S Q F_S(x)\) contracts the radius-\(r\) ball in \(Z\) at each period. Its fixed point \(x(S)\) is continuous in \(S\) by the common contraction factor and continuity of the map at each fixed \(x\). Injectivity of \(L_S\) gives \(QF_S(x(S))=0\). At each endpoint \(S_\pm\), suppose \(\eta(p_S)\) has magnitude greater than

\[
r\|\eta A_S|_Z\|+\|\eta\|B_0
\tag{5}
\]

and that the two signs of \(\eta(p_S)\) are opposite. These signs then persist for \(\eta(F_S(x(S)))\). Some intermediate period has \(F_S(x(S))=0\), and the exact segments join to form a periodic unforced mild solution. If \(\|c_j\|_H>r\) at any node, the solution is nonzero. After rescaling the phase it has the ancient mild identity used in the whole-space breakdown implication, by sending the initial time to \(-\infty\) in the similarity equation and using the free decay \(e^{-t/4}\) and boundedness of the periodic orbit. [Breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

## A preconditioner retaining the full free propagation

The free matching operator \(A^0_S\) has \((A^0_S x)_j=x_j-\mathsf S(h_{j-1})x_{j-1}\). Its inverse is explicit. For \(A^0_Sx=f\), let \(H_{j,k}=\sum_{i=1}^k h_{j-i}\), with \(H_{j,0}=0\). Then

\[
x_j=(I-\mathsf S(S))^{-1}\sum_{k=0}^{J-1}\mathsf S(H_{j,k})f_{j-k}.
\]

This follows by iterating the cyclic equation exactly once and using the semigroup property. Its inverse norm is at most \(\max_j\sum_k e^{-H_{j,k}/4}/(1-e^{-S/4})\). If \(\ell((A^0_S)^{-1}e)\ne0\), the inverse of \(Q A^0_S|_Z\) is

\[
g\longmapsto (A^0_S)^{-1}g-
\frac{\ell((A^0_S)^{-1}g)}{\ell((A^0_S)^{-1}e)}(A^0_S)^{-1}e .
\]

On a compact period bracket with the denominator bounded away from zero this inverse is uniformly bounded and strongly continuous, using strong continuity of \(\mathsf S\) and the uniformly convergent series for \((I-\mathsf S(S))^{-1}\). Denote the phase-slice inverse by \(B_S\) and put \(J_S=B_S Q(A_S-A^0_S)|_Z\). If \(J_S\) is approximated on \(Z\) by \(U_S V_S\) through a finite-dimensional space and \(I+V_S U_S\) is invertible there, set

\[
L_S=\left[I-U_S(I+V_S U_S)^{-1}V_S\right]B_S .
\]

The factor in brackets is \((I+U_S V_S)^{-1}\). It follows that the defect in (4) is bounded by

\[
\|I_Z-L_S Q A_S|_Z\|
\le \|(I+U_S V_S)^{-1}\|\,\|J_S-U_S V_S\| ,
\]

and the inverse norm on the right is at most \(1+\|U_S\|\|(I+V_S U_S)^{-1}\|\|V_S\|\). This makes the part of the linear check involving a large inverse a finite matrix problem plus an operator approximation error.

For each segment, the difference between its exact center variational endpoint \(P_j x=(\mathcal W_j x)(h_j)\) and the free endpoint \(\mathsf S(h_j)x\) is compact. A quantitative approximation starts from \(P_j-\mathsf S(h_j)\), the final-time integral defining \(L_{a_j}\mathcal W_j\). The discarded interval \(h_j-s<\varepsilon\) has norm at most

\[
\sqrt{2/e}\,M_{a_j} e^{\varepsilon/2}\sqrt\varepsilon/(1-\chi_{a_j}).
\]

Cutting the center to \(a_R=a\,\chi(y/R)\) in this final integral changes it by at most the same heat-kernel integral on \([0,h_j]\) with the coefficient
\(\sup(\|a-a_R\|_\infty+C_{\rm Sob}\|\nabla(a-a_R)\|_3)/(1-\chi_{a_j})\).
This tends to zero for the smooth centers with uniform tails \(|a|\lesssim(1+|y|)^{-1}\), \(|\nabla a|\lesssim(1+|y|)^{-2}\). The remaining heat kernel with Leray projection can be sampled at spatial cell centers on its compact source ball and at time representatives on \([\varepsilon,h_j]\). The \(L^2\)-source version of the kernel translation and time-derivative bounds gives operator-norm error by replacing the source volume factor \(|B|^{1/3}\) by \(|B|^{1/2}\). Integrating each finite-rank sample against the source produces a bounded finite collection of linear functionals of the initial vector. The resulting range has finite dimension. The variational vector in these integrals can be computed from the Neumann sum through \(L_{a_j}^k\mathsf S(\cdot)x\), with error at most \(\chi_{a_j}^{k+1}\|x\|_H/(1-\chi_{a_j})\). The same series computes \(d_j\) with error at most \(\chi_{a_j}^{k+1}\delta_j/(1-\chi_{a_j})\). No operator-norm continuity of the full free dilation semigroup is assumed. [Kernel approximation at \(g=1/2\)](RotatingWaveSpectrum.md#approximating-the-full-operator)

## Controlling high angular frequencies of a time-dependent candidate

Let \(a(t)\) be a smooth solenoidal periodic center and \(P_{\ge n}\) the orthogonal projection onto the sum of rotation sectors with \(|m|\ge n\). Axisymmetry of the center is unnecessary for the projected linear equation

\[
w_t=L_0w-P_{\ge n}\mathbb P\bigl[(a\cdot\nabla)w+(w\cdot\nabla)a\bigr]+P_{\ge n}\mathbb P f .
\tag{6}
\]

For \(f=0\), the angular energy argument applies after integrating each circle in \(\phi\). Parseval gives the same angular lower bounds \(n-1\) for the velocity and \(n-2\) for its gradient tensor. The projection drops out when testing against \(w\) in the gradient norm. Bound the strain and Hessian on each circle by \(s(t,r,z)=\sup_\phi[-\lambda_{\min}(S_a)]\) and \(b(t,r,z)=\sup_\phi|\nabla^2a|_F\). Then

\[
2s(t,r,z)+\frac{r\,b(t,r,z)}{n-1}-\frac{(n-2)^2}{r^2}\le\frac14-\sigma
\tag{7}
\]

implies that the homogeneous propagator \(U_{\ge n}(t,s)\) of (6) has norm at most \(e^{-\sigma(t-s)}\). The two angular bounds are applied to the unweighted circle norms of \(w,\nabla w,\nabla^2w\), so they need no pointwise inequality for a superposition of sectors. If \(\nabla a\) and \(r\nabla^2 a\) decay uniformly outside large balls, an explicit \(n\) can be chosen for any \(0<\sigma<1/4\). First use the exterior decay in (7), then bound \(r\) by the ball radius and increase \(n\) on the interior. [Gradient-energy derivation](RotatingWaveSpectrum.md#decay-in-the-high-azimuthal-sectors)

Equation (6) also has a bounded periodic solution operator for \(S\)-periodic \(f\in L^\infty_tL^2_y\). For a uniform subdivision \(h=S/J\), put

\[
\mu_h=\int_0^h\frac{e^{-t/4}}{\sqrt{2e(1-e^{-t})}}\,dt,\qquad
\chi=\mu_h\sup_t(\|a\|_\infty+C_{\rm Sob}\|\nabla a\|_3).
\]

Choose \(J\) with \(\chi<1\). On each interval with zero initial data the forced response has supremum gradient norm at most \(C_h\|f\|_{L^\infty_tL^2_y}\), where \(C_h=\mu_h/(1-\chi)\), by contraction of the local linear integral. The periodic nodal equation has the homogeneous propagator of norm \(e^{-\sigma h}\) in each row and uses the zero-initial endpoints as its source. Its inverse has norm at most \(1/(1-e^{-\sigma h})\) by a geometric series. Combining nodal and within-segment estimates gives

\[
\|w\|_{C_tH}\le C_h\left(1+\frac1{1-e^{-\sigma h}}\right)
                         \|f\|_{L^\infty_tL^2_y}.
\tag{8}
\]

Thus the high part of the periodic linearized equation can be solved for any prescribed low part. Substituting the high response into the low equation gives an exact linear matching problem with a bounded correction. If the center contains only azimuthal frequencies \(|m|\le M\), both inter-sector couplings go through bands of width \(M\) adjacent to \(n\). This follows from equivariance of the projected bilinear term under rotation, which adds the two input frequencies. A spatial approximation is still needed in the retained sectors. The high-sector inverse and its coupling bounds can also be used to estimate discarded angular terms when the center has a validated finite angular truncation error.

## Solving the discarded angular equations with an energy estimate

Use the same azimuthal projection and let \(0<\vartheta<1\). Reserve a fraction \(\vartheta\) of the viscosity by strengthening (7) to

\[
2s(t,r,z)+\frac{r\,b(t,r,z)}{n-1}
-\frac{(1-\vartheta)(n-2)^2}{r^2}\le\frac14-\sigma,\qquad \sigma>0 .
\tag{9}
\]

This condition still holds for some finite \(n\) under the uniform spatial decay assumptions following (7). The viscosity reserve gives a bound for a force in \(L^2_t L^2_y\). Put \(E_w=\|w\|_H^2\), \(T_w=\|\Delta w\|_2\) and \(F=\|P_{\ge n}\mathbb P f\|_2\). For the solution of (6), the gradient energy inequality becomes

\[
\tfrac12 E_w'+\sigma E_w+\vartheta T_w^2\le F T_w\le
\tfrac{1}{4\vartheta}F^2+\vartheta T_w^2 .
\tag{10}
\]

The first inequality follows by pairing the force with \(-\Delta w\). All time \(L^2\) norms below use the period average. Integrating the first inequality over one period gives \(\|\Delta w\|_{L^2_tL^2_y}\le\|P_{\ge n}\mathbb P f\|_{L^2_tL^2_y}/\vartheta\). The completed-square inequality gives \(\|w\|_{L^2_tH}\le\|P_{\ge n}\mathbb P f\|_{L^2_tL^2_y}/(2\sqrt{\sigma\vartheta})\). Integrating it backward against the exponential kernel and summing over previous periods also gives

\[
\|w\|_{L^\infty_tH}^2\le
\frac{S}{2\vartheta(1-e^{-2\sigma S})}\|P_{\ge n}\mathbb P f\|_{L^2_tL^2_y}^2 .
\tag{11}
\]

For a smooth force the solution comes from the periodic nodal inverse above. The gradient energy estimates are justified on finite intervals by the heat-equation change of variables in the angular-energy derivation. Approximating a force in \(L^2_tL^2_y\) by smooth periodic forces gives a limit in \(C_t H\cap L^2_t\dot H^2\) by (10)–(11). The distributional equation passes to the limit and the homogeneous decay gives uniqueness. In particular the inverse \(\mathcal R_H\) on the high angular sectors is bounded from \(Y=L^2_t L^2_y\) to \(Z=C_tH\cap L^2_t\dot H^2\) with the maximum of its two norms, with bound

\[
C_H=\max\left\{\frac1\vartheta,\sqrt{\frac S{2\vartheta(1-e^{-2\sigma S})}}\right\} .
\tag{12}
\]

This bound has no subdivision loss and allows the discarded angular equations to be solved with their full quadratic term. Let \(G(v)=\partial_t v-L_0v+\mathbb P[(v\cdot\nabla)v]\), and \(P_L=I-P_{\ge n}\). Assume the center \(a\) has projected residual in \(Y\). For a prescribed low correction \(z=P_L z\) with \(\|z\|_Z\le r\), write the full trial as \(a+z+w\), with \(w=P_{\ge n}w\). Set

\[
M=\sup_t(\|a(t)\|_\infty+C_{\rm Sob}\|\nabla a(t)\|_3),\qquad K=C_{\rm Sob}^{3/2} .
\]

The linear convective term \(A_a z=\mathbb P[(a\cdot\nabla)z+(z\cdot\nabla)a]\) has norm \(\|A_a z\|_Y\le M\|z\|_Z\). Spatial Sobolev followed by interpolation gives \(\|\nabla v(t)\|_3\le C_{\rm Sob}^{1/2}\|v(t)\|_H^{1/2}\|\Delta v(t)\|_2^{1/2}\). The Sobolev step applies to the norm of the gradient tensor using \(|\nabla|\nabla v||\le |\nabla^2v|\) and \(\|\nabla^2v\|_2=\|\Delta v\|_2\). Hölder with normalized time measure thus gives \(\|\mathbb P[(u\cdot\nabla)v]\|_Y\le K\|u\|_Z\|v\|_Z\).

Since the free operator preserves the azimuthal subspaces, the high projection of the equation is equivalent to

\[
w=-\mathcal R_H P_{\ge n}\left[G(a)+A_a z+\mathbb P[((z+w)\cdot\nabla)(z+w)]\right].
\tag{13}
\]

Let \(d_H\ge\|\mathcal R_H P_{\ge n}G(a)\|_Z\). If

\[
d_H+C_H\bigl(Mr+K(r+b)^2\bigr)\le b,\qquad q=2C_H K(r+b)<1,
\tag{14}
\]

the right hand side contracts in the high ball of radius \(b\). There is one solution \(w(z)\) in that ball, with Lipschitz constant at most \(C_H[M+2K(r+b)]/(1-q)\). This follows by subtracting (13) at two low inputs and absorbing the term proportional to the difference of the high outputs. If the center has azimuthal support \(|m|\le M_0\) and \(n>2M_0\), then \(P_{\ge n}G(a)=0\) and \(d_H=0\) exactly. For such a center, taking \(b=(C_HM+1)r\) satisfies (14) for all sufficiently small positive \(r\). The residual on the low subspace still needs to be eliminated. The reduction solves every angular sector above the cutoff while retaining full radial and temporal dependence.

For the two-step outward-fitted checkpoint, (9) holds at \(n=1067\) with \(\vartheta=1/2\) and \(\sigma=1/4\). To check the pointwise inequality, use the dimensionless trial \(V\) where \(a=(A/\Lambda)V(y/\Lambda)\). Give upper bounds \(B_1,B_2\) on \(r^2s_V,r^3|\nabla^2V|_F\), respectively, with \(r\) dimensionless. Then (9) follows from \(A(2B_1+B_2/(n-1))\le (1-\vartheta)(n-2)^2\). The code differentiates the Fourier coefficients and includes the cylindrical frame rotations in both derivative tensors. It checks the gradient by its trace and curl and checks Hessian symmetry. For each tensor component, use \(R=r^2/(1+|x|^2)\), \(Z=x_3^2/(1+|x|^2)\), \(t_0=1-R-Z\). For fixed powers \(k,j\), bound the angular factor \(R^{k/2}Z^{j/2}\) by \((1-t_0)^{(k+j)/2}\sqrt{k^k j^j/(k+j)^{k+j}}\), with \(0^0=1\). The radial polynomial times \((1-t_0)^{\lfloor(k+j)/2\rfloor}\) is bounded by the largest absolute coefficient in its Bernstein representation. Sum squared component bounds to get the Frobenius norm in each Fourier pair and then apply the triangle inequality across pairs. The trace-free strain bound \(s_V\le\sqrt{2/3}\,|S_V|_F\) gives \(B_1<586\), while \(B_2<68614\). The cutoff comparison uses the exact rational bounds. At the period \(S=4\pi/35\), (12) is at most two since \(1-e^{-S/2}\ge S/(2+S)\) and \(S<2\). The center has support \(|m|\le38\), so the high forcing vanishes. Within the imposed rotation symmetry, the first high sector is \(|m|=1083\). [Reproduce the cutoff calculation](profile_angular_cutoff.py) · [Exact outward-fitted checkpoint](outward-fit-candidate.json)

The cutoff comparison has a strict margin greater than \(40\), as follows by using the rational round-ups \(585.543\) and \(68613.313\). It survives the distant tail and energy repairs. The weighted gradient and Hessian contributions of the cutoff second-tail correction are \(O(R^{-2})\), and those of the energy annulus at fixed logarithmic width are \(O(R^{-1/2})\). The latter bound uses the \(\rho^{-3/2}\) radial envelope and bounded phase amplitude. Take the annulus at azimuthal frequency \(190\), above the possible harmonics of the second-tail repair and below \(1067/2\). Then the amended center and its quadratic residual retain zero high forcing. [Distant tail and energy corrections](CounterrotatingProfile.md#enforcing-the-energy-identity-at-every-phase)

### Why the free inverse must be retained at high temporal frequencies

Let \(\gamma\) be a real temporal frequency. The free semigroup gives \(\|(i\gamma-L_0)^{-1}\|_{H\to H}\le4\). This bound is sharp for every \(\gamma\). For a nonzero smooth toroidal spherical mode \(X=x\times\nabla Y\), a nonzero \(f\in C_c^\infty((0,1))\), and \(R,L>0\), use the solenoidal field

\[
v_{R,L}(y)=|y|^{-1/2-2i\gamma} f\bigl((\log |y|-\log R)/L\bigr)X(y) .
\]

At fixed \(L\) the gradient norm is independent of \(R\) and the gradient norm of \(\Delta v_{R,L}\) is \(O(R^{-2})\). The free first-order operator \(i\gamma+1/2+y\cdot\nabla/2\) gives \(v_{R,L}/4\) plus the same expression with \(f\) replaced by \(f'/(2L)\). Changing variables to logarithmic radius shows that the gradient norm of the extra term divided by \(\|v_{R,L}\|_H\) is \(O(L^{-1})\). Indeed each squared norm is a radial derivative square plus \(\|\nabla_{\mathbb S^2}X\|_2^2\) times the squared radial amplitude, and the latter angular norm is positive. Taking \(R\to\infty\) and then \(L\to\infty\) gives normalized test fields with \(\|(i\gamma-L_0)v_{R,L}\|_H/\|v_{R,L}\|_H\to1/4\). This yields the matching lower bound of \(4\). Thus increasing the temporal frequency alone gives no small factor for the free inverse on the unweighted gradient space. Resolvent approximations can keep the full free part and approximate the localized portion of the linearization.

### A temporal truncation bound for the localized linearization

For a source \(f\) with \(f,|y|f\in L^2\), there is a quantitative high-frequency estimate on the free resolvent with the Leray projector included in the kernel. Write \(T=e^t-1\), \(c_j=(j/(2e))^{j/2}\), and \(K(t)=\mathsf S(t)\mathbb P\). With \(\mathcal O_T\) the kernel of \(e^{T\Delta}\mathbb P\),

\[
K(t)f(x)=e^t\int \mathcal O_T(x-e^{t/2}y)f(y)\,dy .
\]

Set \(F_0=\|f\|_2\) and \(F_1=\||y|f\|_2\). The heat multiplier bounds and the \(L^2\) dilation factor \(e^{-3t/4}\) yield

\[
\begin{aligned}
\|K(t)f\|_H&\le c_1 e^{t/4}T^{-1/2}F_0,\\
\|K'(t)f\|_H&\le \bigl(c_1e^{t/4}T^{-1/2}+c_3e^{5t/4}T^{-3/2}\bigr)F_0
 +\tfrac12 c_2e^{3t/4}T^{-1}F_1 .
\end{aligned}
\]

The derivative terms come from the prefactor, heat time and spatial translation. In the last term, Fourier Cauchy–Schwarz bounds the contributions with sources \(y_j f\) together using \(F_1\). These bounds extend by density from smooth compactly supported sources to the weighted source space.

For \(|\gamma|\ge1\), split the resolvent integral at \(\varepsilon=1/|\gamma|\) and integrate \(e^{-i\gamma t}K(t)f\) by parts on \([\varepsilon,\infty)\). On \((0,1]\), use \(T\ge t\) to bound the first displayed norm by \(2t^{-1/2}F_0\) and the derivative by \((2t^{-1/2}+4t^{-3/2})F_0+(3/2)t^{-1}F_1\). On \([1,\infty)\), the derivative is bounded by \(e^{-t/4}(5F_0+F_1)\) because \(T\ge e^t/2\). This gives the explicit estimate

\[
\|(i\gamma-L_0)^{-1}\mathbb P f\|_H
\le \frac{32}{\sqrt{|\gamma|}}F_0+
\frac{4+2\log |\gamma|}{|\gamma|}F_1 .
\tag{15}
\]

For the source \(f=(a\cdot\nabla)w+(w\cdot\nabla)a\), the unweighted bound is \(F_0\le M\|w\|_H\). Hardy's inequality gives \(F_1\le M_1\|w\|_H\), where \(M_1=\sup_t(\||y|a\|_\infty+2\||y|^2\nabla a\|_\infty)\); the two terms use \(\||y|a\nabla w\|_2\) and \(\|w/|y|\|_2\), respectively. The first moment is taken before applying the Leray projector. Both bounds are finite for the trial's degree \(-1\) velocity tail. By temporal Parseval, on the period circle the part of the free-preconditioned linearization in output frequencies \(|n\omega|\ge\Omega\ge1\) has operator norm on \(L^2_tH\) bounded by

\[
32M\Omega^{-1/2}+M_1(4+2\log\Omega)/\Omega.
\]

This yields a convergent linear elimination of the high temporal coefficients for a prescribed low part once the bound is below one. The decay comes from the finite first moment of the convective source. The retained radial and temporal equations and the nonlinear residual still require a separate certification.
