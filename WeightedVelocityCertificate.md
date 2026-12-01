# A periodic-profile certificate in a weighted velocity norm

A finite verification in a weighted velocity space would give a second way to construct the exact unforced profile. The result below is conditional on verified defect, inverse and sign bounds for a candidate. It uses a pointwise truncation during the verification and gives a separate sufficient inequality ensuring the truncation is inactive at the solution. [Whole-space breakdown implication](MildProfileCertificate.md#from-a-fixed-point-to-clay-breakdown)

## Space and finite approximation

Use the unit phase circle and the weight \(\rho_1(y)=(1+|y|^2)^{-1/2}\). Let \(H\) be the real solenoidal subspace of the space with norm \(\|u\|_H=\|\rho_1 u\|_{L^2_{\theta,y}}\). Solenoidality is imposed distributionally. Let \(Y=L^2_{\theta,y}\) for tensors and let \(\mathcal D_S\) denote the periodic stress response. It maps \(Y\) boundedly into \(H\): the envelope for its \(L^2_\theta L^4_y\) bound is integrable, and \(\rho_1\in L^4_y\). [Stress response and pointwise bounds](ProfileFourier.md#a-compactness-test-using-velocities-and-stresses)

For a compact period interval \(I\) and any \(\varepsilon>0\), choose an integral approximation \(\mathcal C_S\) of \(\mathcal D_S\) with

\[
\sup_{S\in I}\|\mathcal D_S-\mathcal C_S\|_{Y\to H}\le\varepsilon,\qquad
\|\mathcal C_S T\|_H\le M_\varepsilon
\|T\|_{L^1_{\theta,y}(\mathbb T\times B_{R_\varepsilon})}.
\tag{1}
\]

For these bounds the target space can include all vector fields with the same weight. To construct \(\mathcal C_S\), first restrict the heat variable \(v\) to \([v_-,v_+]\subset(0,\infty)\) using the integrable envelope. Restrict the output to a ball using the small \(L^4\) tail of \(\rho_1\). Then restrict the source to \(B_{R_\varepsilon}\) using the \(L^2\) tails of the scaled kernel on this output ball. On the retained set the projected heat derivative is bounded. The phase integral over the retained \(v\)-interval is bounded by a finite number of full phase periods, uniformly over \(I\), which gives the \(L^1\) bound in (1).

The same truncations give operator-norm continuity of \(S\mapsto\mathcal D_S\). Approximate the remaining continuous spatial kernel uniformly by a function piecewise constant in \(v\), and use that every resulting phase operator has the form
\(f\mapsto S\int_{b/S}^{c/S}f(\theta-w)\,dw\).
Its operator norm varies continuously with \(S\), by the variation of the interval kernels in \(L^1\). Source and output cells and a finite phase approximation then give finite-rank approximations in operator norm, if needed for the linearization.

## Response after pointwise truncation

Let \(a\in H\) have envelope \(|a|\le C_a/(1+|y|)\), and choose \(C>C_a\). For each \(y\), let \(P_C\) be the Euclidean projection onto the closed ball of radius \(C/(1+|y|)\) in velocity. Define

\[
F_S(u)=u+\mathcal D_S(P_Cu\otimes P_Cu),\qquad
L_S h=h+\mathcal D_S(a\otimes h+h\otimes a).
\]

The stress in \(F_S\) is defined in \(Y\) by the envelope. Its divergence is projected inside \(\mathcal D_S\). In particular \(F_S\) acts on \(H\) even when the truncated velocity has nonzero divergence.

For \(\|h\|_H,\|k\|_H\le R\), the nonlinear remainder
\(E_S(h)=F_S(a+h)-F_S(a)-L_S h\) satisfies

\[
\|E_S(h)-E_S(k)\|_H\le \gamma_R\|h-k\|_H,\qquad
\gamma_R=\varepsilon L+2R M_\varepsilon(1+R_\varepsilon^2)L_m ,
\tag{2}
\]

where \(L=2(C+C_a)\) and \(L_m=\max(1,L/(C-C_a))\). To see this, compare the two tensor remainders before applying \(\mathcal D_S\). Nonexpansiveness of \(P_C\) bounds their difference by \(L(1+|y|)^{-1}|h-k|\), hence its \(Y\) norm is at most \(L\|h-k\|_H\). At points where both increments have size at most \((C-C_a)/(1+|y|)\) the projections are inactive and the remainder difference is bounded by \((|h|+|k|)|h-k|\). At the other points the same bound with factor \(L_m\) follows from the first bound and the size of the larger increment. The \(L^1\) norm of this difference on \(B_{R_\varepsilon}\) is then at most \(2R(1+R_\varepsilon^2)L_m\|h-k\|_H\), by weighted Cauchy–Schwarz. Combining the two estimates with (1) gives (2). In particular \(L_S\) is the Fréchet derivative at \(a\), uniformly over the period interval, even though arbitrarily small weighted-norm increments can cross the pointwise cutoff.

## Sufficient inequalities for an exact unforced profile

Choose bounded real linear functionals \(\ell,\eta\) on \(H\) and \(e\in H\) with \(\eta(e)=1\). Set \(Z=\ker\ell\), \(Q=I-e\eta\), and choose a bounded injective \(J:\ker\eta\to Z\). For an interval \(I=[S_-,S_+]\), define

\[
Y_0=\sup_{S\in I}\|JQF_S(a)\|_H,\qquad
\alpha=\sup_{S\in I}\|I_Z-JQ L_S|_Z\|,\qquad
\kappa=\alpha+\|JQ\|\gamma_R.
\]

Suppose \(Y_0+\kappa R\le R\), \(\kappa<1\), and \(R<\|a\|_H\). Then \(h\mapsto h-JQF_S(a+h)\) is a contraction on the closed radius-\(R\) ball in \(Z\). Its solution \(h(S)\) depends continuously on \(S\) and satisfies \(QF_S(a+h(S))=0\). If \(\eta(F_{S_\pm}(a))\) have opposite signs with magnitudes larger than

\[
R\bigl(\|\eta L_{S_\pm}|_Z\|+\|\eta\|\gamma_R\bigr),
\tag{3}
\]

the scalar equation has a zero at an intermediate period. Thus \(U=a+h(S)\) is a nonzero solution of the truncated equation. This follows by the same phase-slice and scalar-bracket argument as for the gradient-space certificate. [Phase-slice argument](MildProfileCertificate.md#a-contraction-and-period-bracket)

Let

\[
B_a=\sup_{S\in I}\|(1+|y|)\mathcal D_S(a\otimes a)\|_\infty .
\]

For the truncated solution, the difference \(P_C U\otimes P_C U-a\otimes a\) has pointwise stress envelope at most \(2C^2\) and \(Y\) norm at most \(2CR\). The stress estimate in the weighted pointwise norm therefore gives

\[
 \|(1+|y|)U\|_\infty\le B_a+C_3(2C^2)^{3/5}(2CR)^{2/5}.
\tag{4}
\]

If the right side is strictly below \(C\), then \(P_C U=U\) almost everywhere. The result is the true unforced mild profile with the Type I envelope. The velocity compactness proof gives its negative-time regularity and the required periodic decay. The constants in (4) are uniform in the period bracket, using the pointwise response estimate at each fixed period. [Pointwise stress estimate](ProfileFourier.md#controlling-the-pointwise-envelope-of-a-stress-response)

The new ingredients for a numerical verification are an inverse estimate for \(Q L_S|_Z\) in the weighted space, bounds in (1), and the explicit enclosure in (4). The current candidates have measurable weighted residual defects, and no inverse or scalar sign bracket has yet been verified for them.

## A pointwise certificate without truncating the velocity

Use the norms \(\|w\|_{\mathcal V}=\|(1+|y|)w\|_\infty\) and \(\|T\|_{\mathcal E}=\|(1+|y|)^2T\|_\infty\), with all measurable vectors and tensors allowed. Moving to the phase of the leading trace makes the stress response compact and continuous in period in these norms. Put \(\tau(r)=\log(1+r^2)\), define \(\mathscr T_S w(\theta,y)=w(\theta+\tau(|y|)/S,y)\), and write \(\widetilde{\mathcal D}_S=\mathscr T_S\mathcal D_S\mathscr T_S^{-1}\). Both changes of phase are isometries in the corresponding norms.

For \(r>0\), use \(u=r e^{-v/2}\) in the scaled heat integral. With the tensor contraction implicit, this gives

\[
r\widetilde{\mathcal D}_S T(\theta,r\Omega)
=2\int_0^r\!\int_{\mathbb R^3}\nabla\mathcal O_{1-u^2/r^2}(u\Omega-z)
 T\!\left(\theta+\frac{\tau(r)-2\log r+2\log u-\tau(|z|)}{S},z\right)dz\,du.
\tag{5}
\]

Define \(\widetilde{\mathcal H}_S T(\theta,\Omega)\) by integrating over \(0<u<\infty\) in (5) at heat time 1 and with \(\tau(r)-2\log r\) omitted from the phase. If \(M=\|T\|_{\mathcal E}\), then for \(r\ge2\)

\[
\left|r\widetilde{\mathcal D}_S T(\theta,r\Omega)-
 \widetilde{\mathcal H}_S T\left(\theta+\frac{\tau(r)-2\log r}{S},\Omega\right)\right|
\le \frac{CM}{r}.
\tag{6}
\]

For \(u\le r/2\), the heat time is at least \(3/4\). The time derivative of \(\nabla\mathcal O_t\) equals \(\nabla\Delta G_t I-\nabla^3G_t\) in component notation with the corresponding indices, so its convolution with \((1+|z|)^{-2}\) is bounded by \(C(1+u)^{-2}\) there. Integrating the heat-time difference gives \(CMr^{-2}\int_0^{r/2}u^2(1+u)^{-2}\,du\le CM/r\). For \(u\ge r/2\), the heat-time-one tail gives \(CM/r\). The contribution up to \(r\) at varying heat time is bounded by \(CM\int_{r/2}^{r}(1-u^2/r^2)^{-1/2}(1+u)^{-2}\,du\), also at most \(CM/r\). The phases being compared in these estimates agree exactly.

Here is a construction of uniform finite-rank approximations. For the trace, discarding \(u\) outside \([u_-,u_+]\) costs at most \(CM(u_-+u_+^{-1})\) by the heat-time-one convolution bound. Discarding large \(|z|\) on the retained interval has uniformly small cost by kernel decay. On the compact remainder use \(p=2\log u\) and approximate the kernel, including the Jacobian, by a function constant on cells in \(p,\Omega,z\). For each \(p\) interval \([b,c]\), the phase integration is

\[
\int_b^c T\!\left(\theta+\frac{p-\tau(|z|)}{S},z\right)dp
=S\int_{(b-\tau(|z|))/S}^{(c-\tau(|z|))/S}T(\theta+w,z)\,dw .
\tag{7}
\]

The variation of the interval kernel in \(L^1\) gives uniform phase equicontinuity and uniform operator-norm continuity in \(S\). The genuine trace is also uniformly equicontinuous in \(\Omega\), by continuity of the retained kernel. Interpolation in phase for each output angular cell gives finite rank. All errors can be made small uniformly for \(S\) in a compact positive interval. In (6) the extra phase tends to zero independently of direction and uniformly in \(S\), so the trace at phase \(\theta\) can be used beyond a sufficiently large radius with uniformly small \(\mathcal V\) error.

The trace also has a quantitative modulus. Write \(K=\nabla\mathcal O_1\), and absorb the Jacobian in \(g(p,\Omega,z)=uK(u\Omega-z)\), where \(u=e^{p/2}\). Truncating at \(u=L\ge2\), the weighted \(L^1_{p,z}\) norm of the distributional \(p\) derivative of \(g\mathbf 1_{u\le L}\) is at most \(C\log(2+L)\), with source weight \((1+|z|)^{-2}\). In fact \(\partial_p g=(u/2)K+(u^2/2)\Omega\cdot\nabla K\), and the convolutions of both kernels against the weight are bounded by \(C(1+u)^{-2}\). The jump at \(u=L\) is bounded by \(CL(1+L)^{-2}\), and the discarded trace tail is at most \(CM/L\). A phase translation by \(h\) translates the kernel in \(p\) by \(Sh\). Taking \(L=\max(2,|h|^{-1})\) gives modulus \(C_I M |h|\log(2/|h|)\) for \(0<|h|\le1/2\). Equation (6) therefore holds with the unshifted trace and a possibly larger constant \(C_I\).

The trace is Lipschitz in period in operator norm. Use \(w=(p-\tau(|z|))/S\) so the kernel is \(Sg(Sw+\tau(|z|),\Omega,z)\). Its period derivative, integrated in \(w,z\) with the stress weight, is uniformly bounded if

\[
\int_0^\infty\!\int_{\mathbb R^3}\frac{|2\log u-\tau(|z|)|}{(1+|z|)^2}
\bigl(|K(u\Omega-z)|+u|\nabla K(u\Omega-z)|\bigr)\,dz\,du<\infty.
\tag{8}
\]

For \(u\le2\), the \(|\log u|\) factor is integrable and the weighted logarithm in \(z\) is bounded. For \(u>2\) and \(|z-u\Omega|\le u/2\), the phase difference is bounded by \(C(1+|z-u\Omega|)/u\) and the stress weight by \(Cu^{-2}\). The first moments of \(|K|\) over a ball and of \(|\nabla K|\) over all space grow at most logarithmically and remain bounded, respectively. This gives an integrable bound \(C(u^{-3}\log(2+u)+u^{-2})\). In the remaining part with \(|z|\le2u\), kernel decay and the phase bound \(C\log u\) give \(Cu^{-3}\log u\). On \(|z|>2u\), use \(C(1+\log(|z|/u))\) for the phase and integrate the kernel decay to get \(Cu^{-3}\). This proves (8), uniformly in \(\Omega\), and justifies integrating the period derivative in the weighted \(L^1\) kernel norm.

For the output inside that radius, discard \(v\) near zero and infinity in the scaled heat integral using the weighted integrable kernel bound. With \(|y|\le R\), the discarded costs are \(O(M\sqrt{v_-})\) and \(O_R(M e^{-v_+/2})\), respectively. Discard large \(|z|\) next. On the compact remainder approximate the kernel by a function constant on cells in \(v,y,z\). For each \(v\) interval the phase average now has endpoints \((\tau(|y|)-v-\tau(|z|))/S\). In the phase average one can replace \(\tau(|y|)\) by its value at a representative of the output cell, by the same interval-kernel bound as in (7). Interpolating the resulting averages in phase yields finite rank, uniformly in period. Combining this bounded-region approximation with the lifted trace times \(r^{-1}\) outside the region proves that \(\widetilde{\mathcal D}_S:\mathcal E\to\mathcal V\) is compact and norm-continuous in \(S\).

The full operator has a uniform period modulus of order \(h(1+|\log h|)\) for \(0<h=|S-S'|\le1/2\) on a compact positive period interval. To prove it, truncate \(v\ge\epsilon\) and denote the scaled kernel by \(k(v,y,z)=a\nabla\mathcal O_{1-e^{-v}}(ay-z)\), with \(a=e^{-v/2}\). In the truncated formula use \(b=(\tau(|y|)-\tau(|z|)-v)/S\) as the integration variable. Write \(c=\tau(|y|)-\tau(|z|)-v\). The variation in the resulting weighted \(L^1_{b,z}\) kernel per unit change of period is bounded by a constant depending on the period interval times

\[
(1+|y|)\int_{\mathbb R^3}\frac{|c(\epsilon,y,z)k(\epsilon,y,z)|
+\int_\epsilon^\infty(|k|+|c\partial_v k|)\,dv}{(1+|z|)^2}dz.
\]

The first term accounts for the moving cutoff and follows by integrating the jump in the kernel as the period moves. The interior terms follow by differentiating the density \(Sk\) at fixed \(b,z\). For \(v\le1\), put \(u=a|y|\), \(d=|ay-z|\) and \(\sigma=(1-e^{-v})^{1/2}\). Then \(|c|\le d+v\), because \(c=\tau(u)-\tau(|z|)+\log((u^2+a^2)/(1+u^2))\) and \(\|\nabla\tau\|_\infty\le1\). Against the stress weight, convolution of \((\sigma+d)^{-p}\), for \(p=4,5,6\), is bounded by \(C\sigma^{3-p}(1+u)^{-2}\). The corresponding bound with \(d(\sigma+d)^{-4}\) is \(C(1+u)^{-2}\log(2+u/\sigma+1/\sigma)\): locally at the convolution center it is a logarithmic radial integral, and the complement is bounded by the spatial tail. Since \((1+|y|)a\le C(1+u)\), these estimates bound the cutoff term by \(C(1+|\log\epsilon|)\). The interior term from differentiating \(a\) is integrable. The heat-time derivative costs at most \(C(\sigma^{-2}+v\sigma^{-3})\) after using \(|c|\le d+v\), while differentiating \(ay\) costs \(C(\sigma^{-1}+v\sigma^{-2})\). Thus the short-time interior cost is also \(O(1+|\log\epsilon|)\).

For \(v\ge1\) and \(|y|\ge1\), change variables to \(u=a|y|\). There \(c=2\log u-\tau(|z|)+\log(1+|y|^{-2})\), and the heat time is bounded below. The proof of (8) bounds both the kernel and its spatial derivative contribution, and the heat-time derivative has stronger spatial decay. For \(|y|<1\) the exponential factor \(a\) absorbs the growth in \(v\). The long-time cost is therefore uniformly bounded. The part \(v<\epsilon\) of each operator costs \(O(\sqrt\epsilon)\). Taking \(\epsilon=h^2\) proves the full period modulus.

### Cell averaging with a bounded projection

For a fixed period, phase translation by \(h\) changes an adjusted response by at most \(CM\sqrt{S|h|}\) in \(\mathcal V\) when \(S|h|\le1/2\). Truncate to \(v\ge\epsilon\) and \(u\le L\) as in (10). Translating the phase now translates the truncated kernel in \(v\) by \(S h\), with the shifts depending on \(|y|\) and \(|z|\) cancelling. The weighted \(L^1_{v,z}\) norm of its derivative, including the cutoff jump, is bounded by \(C(\epsilon^{-1/2}+\log(2+L)+\log(2/\epsilon))\) by the kernel calculation in (11). The discarded norm is at most \(CM(\sqrt\epsilon+L^{-1})\). With \(\epsilon=S|h|\), \(L=\max(2,(S|h|)^{-1/2})\), these give the announced modulus.

The weighted response \((1+|y|)\widetilde{\mathcal D}_S T(\theta,y)\) changes by at most \(CM\sqrt d\) under spatial displacement of length \(d\le1/2\). To compare points \(y,y'\), first align their two phase shifts by shifting \(\theta\) by \((\tau(|y'|)-\tau(|y|))/S\) in one output. That costs \(CM\sqrt d\) by the phase modulus. With the phases aligned, only the spatial kernel and the weight change. Discarding \(v<\epsilon\) costs \(CM\sqrt\epsilon\). On the retained part, the weighted spatial derivative of the scaled kernel after convolution is bounded by \(CM a\sigma^{-2}\) since \((1+|y|)a^2(1+a|y|)^{-2}\le C a\). The integral of this bound is at most \(CM(1+|\log\epsilon|)\). The difference of the weight itself costs \(CMd\). Taking \(\epsilon=d^2\) and adding the phase term proves the estimate.

For the trace the angular modulus is \(CM b(1+|\log b|)\) for angular displacements of length \(b\le1/2\). Truncate its integral at \(u=1/b\), at cost \(CMb\), and differentiate the kernel in angle. The derivative adds the factor \(u\), giving \(CM\int_0^{1/b}u(1+u)^{-2}du\) times the angular displacement. The trace phase modulus was proved after (7).

These bounds give a finite-dimensional projection of norm one on \(\mathcal V\). Average the weighted velocity \((1+|y|)w\) over cells of phase diameter at most \(h\) and spatial diameter at most \(d\) in \(|y|\le R\). Outside, use weighted averages over the corresponding phase and angular cells, taken in the annulus \(R<|y|<2R\), and use each such average at every exterior radius in its angular cell. Divide by \(1+|y|\) to get \(Pw\). This is a projection because the weighted result is constant on each cell, including its annular averaging region. Its operator norm is one by the averaging bound. On a compact period interval it satisfies

\[
\sup_{S\in I}\|(I-P)\widetilde{\mathcal D}_S\|_{\mathcal E\to\mathcal V}
\le C_I\bigl(R^{-1}+\sqrt h+\sqrt d+b(1+|\log b|)\bigr)
\]

for (R\ge2) and small positive cell diameters \(h,d,b\). On the core this follows from the two pointwise moduli, and on the tail it follows from (6) and the trace moduli. Hence the exact projected operator \(D_S^0=P\widetilde{\mathcal D}_S\) can be used in the degree test, with \(\|P\|=1\) and \(\|I-P\|\le2\). Evaluating its finite coefficients still requires validated quadrature.

In \(\mathcal V\), set \(B_S(w,z)=-\widetilde{\mathcal D}_S(w\otimes z)\) and \(F_S(w)=w-B_S(w,w)\). The tensor product has norm at most \(\|w\|_{\mathcal V}\|z\|_{\mathcal V}\), so the phase-slice contraction and scalar period bracket apply with the exact quadratic remainder. Here \(DF_S(a)-I\) has finite-rank approximations in operator norm from (5)–(7). It is convenient to include all vector fields in \(\mathcal V\) because the physical divergence constraint depends on \(S\) after the phase change. At any fixed point the physical velocity \(\mathscr T_S^{-1}w\) is automatically solenoidal by the projection in \(\mathcal D_S\). Its pointwise bound gives the physical \(L^4\) regularity used in the velocity compactness argument, and a nonzero fixed point supplies the periodic profile premise of the authors' breakdown theorem. A verified defect, phase-slice inverse and scalar sign bracket remain necessary to apply this test to a specific profile. [Contraction and scalar bracket](MildProfileCertificate.md#a-contraction-and-period-bracket) · [Regularity from the velocity envelope](ProfileFourier.md#a-compactness-test-using-velocities-and-stresses)

The current trials are invariant under \(R_*:(y_1,y_2,y_3)\mapsto(y_1,-y_2,-y_3)\), and a half-phase shift equals a rotation by \(\pi/19\). These conditions define a closed fixed subspace of \(\mathcal V\) for a finite group of rotations and phase shifts. The phase adjustment commutes with this group, and the orthogonal covariance of the heat kernel and projector makes the nonlinear response preserve the subspace. Finite-rank approximations can be averaged over the group on the output without increasing the error. The infinitesimal axial rotation of a smooth symmetric center, whenever it belongs to \(\mathcal V\), changes sign under \(R_*\) because \(R_*\) conjugates axial rotations to their inverses. A nonzero such direction lies outside the fixed subspace. The temporal phase tangent preserves the symmetries and still needs the phase condition. [Trial symmetries](CounterrotatingProfile.md)

### A uniform terminal-trace gap at bounded envelope and period

Fix a period interval \(I\Subset(0,\infty)\) and a bound \(C\) for the Type I envelope. The set of nonzero exact adjusted profiles with \(S\in I\) and \(\|w\|_{\mathcal V}\le C\) is compact in \(I\times\mathcal V\). For any sequence, first extract periods converging to \(S_*\). Since the stresses are bounded in \(\mathcal E\), compactness at \(S_*\) and norm continuity in period make the corresponding velocities precompact. The exact equation passes to the limit. With \(K_I=\sup_{S\in I}\|\widetilde{\mathcal D}_S\|\le128\pi\), every nonzero exact velocity obeys \(\|w\|_{\mathcal V}\ge K_I^{-1}\) by the quadratic equation, so the limit stays nonzero. [Explicit stress response constant](ProfileFourier.md#controlling-the-pointwise-envelope-of-a-stress-response)

The continuous trace map on this set is \((S,w)\mapsto -\widetilde{\mathcal H}_S(w\otimes w)\) in \(C(\mathbb T\times\mathbb S^2)\). A zero trace would give \(w=O((1+|y|)^{-2})\), by (6), so the physical solution would be uniformly bounded in \(L^3\) up to time zero. The endpoint regularity theorem would give bounded velocity near the origin at time zero. Repeating the physical rescaling at any point of the profile at earlier and earlier similarity scales would then force the profile to be zero. [Escauriaza–Seregin–Šverák, Theorem 1.3](https://www.mathnet.ru/links/9be8004cf2be198cd1f6f6011fa93ed7/rm609_eng.pdf)

Consequently, if the compact set is nonempty, the \(L^2(\mathbb T\times\mathbb S^2)\) norm of the trace has a strictly positive minimum. Moreover a single finite projection on temporal Fourier modes and spherical harmonics has norm uniformly bounded below on the entire set. Indeed the finite spectral projections converge strongly to the identity in \(L^2\) and their norm is one, giving uniform convergence on the compact trace image. This is a restriction on all exact profiles under the fixed envelope and period bounds. The argument gives no numerical value for the gap or the number of modes.

### A finite degree test for an approximate profile

Compactness also allows an existence test by boundary enclosures and degree. Let \(D_S^0:\mathcal E\to E\) be a norm-continuous family of linear approximations with common finite-dimensional range space \(E\subset\mathcal V\), with \(\sup_{S\in I}\|\widetilde{\mathcal D}_S-D_S^0\|\le\epsilon\). Let \(P\) be a bounded projection onto \(E\), \(a\in E\) a center, and \(\ell\) a bounded real linear phase functional. Choose a bounded open set \(O\subset\mathbb R\times E\) with \(\overline O\subset I\times E\), and write \(M=\sup_{(S,p)\in\overline O}\|a+p\|_{\mathcal V}\). The finite map is

\[
g(S,p)=\left(\ell(p),\ a+p+D_S^0((a+p)\otimes(a+p))\right).
\]

Use the maximum of the absolute scalar norm and the \(\mathcal V\) norm for its output. Suppose \(\inf_{\overline O}\|a+p\|_{\mathcal V}>0\) and there are numbers \(r,d>0\) with

\[
\begin{aligned}
\inf_{\partial O}\|g(S,p)\|&\ge d,\\
\|I-P\|\epsilon(M+r)^2&<r,\\
\max\{\|\ell\|r,\ \|P\|[\epsilon M^2+K_I(2Mr+r^2)]\}&<d.
\end{aligned}
\tag{9}
\]

If \(g\) has nonzero Brouwer degree about zero in \(O\), there is a nonzero exact profile at a period in \(I\). To see this, write the correction as \(p+q\) with \(Pq=0\) and \(\|q\|<r\). Interpolate linearly between the product map \((g(S,p),q)\) and the full map with components

\[
\left(\ell(p+q),\ a+p+P\widetilde{\mathcal D}_S((a+p+q)^{\otimes2}),\ q+(I-P)\widetilde{\mathcal D}_S((a+p+q)^{\otimes2})\right).
\]

The equation in \(\ker P\) bounds every possible homotopy zero by \(\|q\|\le\|I-P\|\epsilon(M+r)^2\). This rules out a zero on the high-coordinate boundary. The finite components of the homotopy differ from \(g\) by at most the last line of (9), so a zero cannot occur on \(\partial O\) either. The homotopy is the identity plus a compact map, with compactness uniform in \(S\) from the operator family above. Leray–Schauder homotopy invariance and the finite-dimensional reduction at the product map give the asserted zero. Its velocity is nonzero because its projection is \(a+p\). The finite boundary enclosure and degree for an actual candidate remain to be established. [Leray and Schauder, 1934](https://numdam.org/articles/10.24033/asens.836/)

#### Finite detection of an isolated profile with nonzero degree

For this certificate there is a converse under a topological hypothesis on the exact profile. Let \((S_*,w_*)\) be an interior zero with \(w_*\ne0\). Suppose it is isolated for

\[
 G(S,w)=\bigl(\ell(w-w_*),\ w+\widetilde{\mathcal D}_S(w\otimes w)\bigr)
\]

and has nonzero local Leray–Schauder degree. Use a single ambient fixed space for \(w\) and all periods. For example, the half-turn fixed space removes the infinitesimal axial-rotation direction when it is nonzero. The remaining scalar equation fixes the time phase. This hypothesis permits a degenerate derivative, provided the local degree is nonzero.

Use the cell projections \(P_j\) of norm one, with common range \(E_j\) at every period for each fixed \(j\), and \(\epsilon_j=\sup_{S\in I}\|(I-P_j)\widetilde{\mathcal D}_S\|\to0\). Since \(w_*\) is a quadratic response of finite envelope, \(\|P_jw_*-w_*\|\le\epsilon_j\|w_*\|^2\). Choose \(a_j\in E_j\) with rational cell coefficients approaching \(P_j w_*\), and a rational \(S_j\to S_*\). Use a small fixed radius for a ball around \((S_j,a_j)\) in the product of the period coordinate and the weighted componentwise supremum norm. For all sufficiently large \(j\) its boundary lies in a fixed annulus about \((S_*,w_*)\) on which \(G\) has no zero. Both its closure and the annulus can be chosen within the positive period bracket and away from zero velocity.

The map \(G\) has a positive uniform gap \(\gamma\) on that annulus. Indeed it is the identity plus a map compact on the annulus, with the first output in a finite-dimensional space and the second compact part given by the uniformly compact family of stress responses. If its norm tended to zero at points in the annulus, subtracting their compact parts would make a subsequence of the points converge to a zero there. The maps

\[
 G_j(S,w)=\bigl(\ell(w-a_j),\ w+P_j\widetilde{\mathcal D}_S(w\otimes w)\bigr)
\]

converge uniformly to \(G\) there, since only the output of the response is projected and the stresses are bounded. Excision and straight-line homotopy therefore give the nonzero local degree of \(G\) to \(G_j\) on the shifted balls for all sufficiently large \(j\). The compact part of \(G_j\) takes values in \(\mathbb R\times E_j\), so its degree equals the Brouwer degree on the intersection of that ball with the finite space. This finite map is exactly \(g_j\) from (9) with \(a=a_j\) and \(D_S^0=P_j\widetilde{\mathcal D}_S\).

The finite boundary gap is at least \(\gamma/2\) for large \(j\). The velocity bound \(M\) remains uniform, and \(\|I-P_j\|\le2\). Thus choosing the high-coordinate radius comparable to \(\sqrt{\epsilon_j}\) makes both error inequalities in (9) strict. The finite certificate consequently exists for every sufficiently fine projection in this setting. If the finite maps and approximation errors have validated effective enclosures, a sufficiently fine rational simplicial approximation also certifies the boundary gap and the nonzero Brouwer degree by homotopy. For scalar boxes in cell coordinates this can be a finite enumeration of meshes and margins. This is a completeness property for isolated nonzero-degree backward periodic profiles in the chosen envelope. It supplies neither such a profile nor a finiteness bound for locating one.

### A fixed-point test with amplitude and rotational phase normalized

For the steady rotating branch there is a different sufficient test that does not require a linearized inverse. Work in the axial Fourier sequence space whose norm is the sum of the pointwise velocity envelope norms of the individual modes, in the common coordinates of the rotation adjustment below. One may restrict to fields invariant under rotation by \(2\pi/m_0\), for an integer \(m_0\ge1\). Normalize the rotation action \(R_\theta\) to mean a physical rotation by \(\theta/m_0\). It is strongly continuous and isometric in the sequence norm. Choose a bounded complex-valued real linear functional \(\ell\) of the fundamental angular mode with \(\ell(R_\theta w)=e^{i\theta}\ell(w)\). Choose its Fourier sign accordingly. The quadratic free stress map \(B_\alpha(w,w)\) is equivariant for this action. It is jointly compact on bounded sets for \(\alpha\) in a compact interval by the angular tail bound and the finite-rank spatial kernel approximations for each retained harmonic. The sequence norm makes the stress product bounded by the product of the velocity norms. [Rotating stress operator](#allowing-a-rotation-in-the-similarity-symmetry)

Let \(I=[\alpha_-,\alpha_+]\), let \(a\) have \(\ell(a)=1\), and let \(\mathcal C=\{w:\ell(w)=1,\ \|w-a\|\le r\}\). For \((\alpha,w)\in I\times\mathcal C\), write

\[
\beta=\ell(B_\alpha(w,w)),\qquad
N_\alpha(w)=|\beta|^{-1}R_{-\arg\beta}B_\alpha(w,w).
\]

Suppose \(\operatorname{Re}\beta\ge m>0\) on this whole set, \(N_\alpha(w)\in\mathcal C\) throughout, and uniformly for \(w\in\mathcal C\),

\[
\operatorname{Im}\ell(B_{\alpha_-}(w,w))<0,\qquad
\operatorname{Im}\ell(B_{\alpha_+}(w,w))>0 .
\]

Then a nonzero exact rotating profile exists for some \(\alpha\in I\). Indeed, for any \(\eta>0\), the map

\[
(\alpha,w)\ \longmapsto\
\bigl(\operatorname{clip}_{I}(\alpha-\eta\arg\beta),\,N_\alpha(w)\bigr)
\]

is continuous and compact and maps the closed bounded convex set \(I\times\mathcal C\) into itself. The phase normalization is well defined on the right half-plane. Joint compactness is preserved by rotations because the action is jointly continuous on the compact closure of the quadratic image. Schauder's theorem gives a fixed point. The strict endpoint signs move either endpoint inward, so its parameter lies in the interior and \(\arg\beta=0\). Thus \(B_\alpha(w,w)=\beta w\) with \(\beta>0\). By homogeneity \(W=w/\beta\) is an exact nonzero fixed point, and undoing the coordinate adjustment yields the physical rotating profile. The condition \(\ell(w)=1\) supplies nontriviality. Reversing the endpoint signs is allowed by using \(\alpha+\eta\arg\beta\) in the first component.

For a finite approximation \(B_\alpha^0\), suppose \(\|B_\alpha(w,w)-B_\alpha^0(w,w)\|\le d\) on the set and write \(e=\|\ell\|d\), \(\beta^0=\ell(B_\alpha^0(w,w))\). It suffices to verify \(\operatorname{Re}\beta^0\ge m+e\) and the endpoint signs with margins greater than \(e\). The segment from \(\beta^0\) to \(\beta\) stays where the real part is at least \(m\), giving \(|\arg\beta-\arg\beta^0|\le e/m\). If \(\|B_\alpha^0(w,w)\|\le M_0\) and \(\|\partial_\theta R_\theta B_\alpha^0(w,w)\|\le M_1\), then

\[
\|N_\alpha(w)-N_\alpha^0(w)\|
\le d/m + (M_0+M_1)e/m^2 .
\]

Here \(N^0\) is formed from \(B_\alpha^0,\beta^0\) by the same normalization. The first term accounts for the unnormalized response error. The other terms use the reciprocals of the two moduli and the rotation difference. A finite range with finitely many angular modes gives an explicit \(M_1\) by multiplying each mode bound by its normalized mode number. The margin on \(N^0\) must hold uniformly over the full shape set, using a bounded finite projection and bounds for the discarded inputs if needed. The calculations so far give neither such an inward bound nor a verified bracket of the endpoint phases.

#### A certificate using separate boxes for the resolved directions

The phase condition and the resolved shape equations can be verified together through signed residuals on a box. Let \(X_0=\ker\ell\), choose \(k\in X\) with \(\ell(k)=i\), and set \(w=a+p+q\), where \(\ell(a)=1\). Let \(P\) be a bounded finite-rank projection on \(X_0\), put \(Q=1-P\), and let \(p\) range over a box in coordinates on \(PX_0\), with \(\|q\|\le r\) in \(QX_0\). Write \(K\) for the product of the box and the frequency interval, and \(s=(\alpha,p)\) for its coordinates. Use the unnormalized residuals

\[
\beta=\ell(B_\alpha(w,w)),\qquad c=\operatorname{Re}\beta,
\qquad d=B_\alpha(w,w)-k\operatorname{Im}\beta-cw\in X_0.
\]

Assume \(c\ge m>0\). Let \(A\) be an invertible real matrix acting on the coordinates of \((\operatorname{Im}\beta,Pd)\). Require \([A(\operatorname{Im}\beta,Pd)]_j>0\) on the lower face of \(K\) in coordinate \(j\) and \(<0\) on the upper face, uniformly over the other coordinates and the unresolved ball. The matrix can mix the frequency and shape equations. In particular, the sign of \(\operatorname{Im}\beta\) alone need not hold on the whole frequency face. For the unresolved ball, require

\[
\left\|Q\bigl(B_\alpha(w,w)-k\operatorname{Im}\beta-ca\bigr)\right\|\le cr.
\tag{10}
\]

The argument of \(Q\) lies in \(X_0\). The compact map sending the resolved coordinates to \(\operatorname{clip}_K(s+A(\operatorname{Im}\beta,Pd))\) and the unresolved coordinates to \(c^{-1}Q(B_\alpha(w,w)-k\operatorname{Im}\beta-ca)\) maps the whole closed convex set into itself. Compactness of the second coordinate follows from joint compactness of \(B\), finite rank of the scalar terms, and \(m\le c\) on the bounded set. At a Schauder fixed point every resolved coordinate is interior by the signs on the faces. Thus \(\operatorname{Im}\beta=0\), \(Pd=0\) and \(Qd=0\). Then \(B_\alpha(w,w)=cw\), and \(w/c\) is the exact nonzero profile. This proof uses no angular rephasing and no divisions in the sufficient inequalities. For fixed \(\alpha\), the signed finite residuals and \(c\) are polynomials in the shape, and pressure-free adjoint tests can supply the resolved coordinates if chosen as the dual coefficients of \(P\). An approximation to the full response still needs a rigorous bound for (10).

The resolved signs can be checked by derivative bounds at a numerical center. Let the coordinates of \(s-s_*\) have radii \(r_i\), and write \(g=A(\operatorname{Im}\beta,Pd)\). Suppose \(|g_j(s_*,q)|\le e_j\) for all \(q\) in the unresolved ball and \(|\partial_i g_j(s,q)+\mathbf 1_{i=j}|\le \Gamma_{ji}\) throughout the box. Then its two faces in coordinate \(j\) have the required strict signs whenever \(e_j+\sum_i\Gamma_{ji}r_i<r_j\). This follows by integrating along the segment from \(s_*\) to \(s\) with \(q\) fixed. The radii may favor directions that affect the phase weakly. The pressure-free lower displacement test for an isotropic ball therefore does not itself preclude such a box. An inverse of the finite sampled derivative supplies a candidate for \(A\), with a minus sign to orient the face inequalities. The remaining uniform derivative and unresolved-ball bounds are essential.

There is also a directional alternative to (10). For \(D\ge\sup\|Qd\|\), suppose some \(\delta>0\) has the property that any real dual functional \(f\) on \(QX_0\) with \(\|f\|\le1\) and \(f(q)\ge r-\delta\) satisfies \(f(Qd)\le0\). Update the unresolved coordinate by \(q+\theta Qd\) for \(0<\theta\), \(\theta D\le\delta\) and \(\theta\sup c\le1\). Each such dual functional remains at most \(r\) after the update. The others remain at most \(r\) by the bound \(D\). By duality the update stays in the ball. Its form \((1-\theta c)q+\theta Q(B_\alpha(w,w)-k\operatorname{Im}\beta-ca)\) contracts the Kuratowski measure of noncompactness by at most \(1-\theta m<1\). Indeed, cover any bounded set by pieces bounding the diameter of \(q\), and subdivide those pieces by a finite arbitrarily fine partition of the bounded scalar interval for \(c\). The diameter estimate for \((1-\theta c)q\) is \((1-\theta m)\operatorname{diam}(q)+\theta r\operatorname{diam}(c)\). The remaining terms and all the resolved outputs have relatively compact range. Darbo's theorem gives a fixed point, with the same equations as before. The directional bound must hold on all active faces of the unresolved ball. Making the step small alone supplies no such bound. [Darbo, 1955](https://www.numdam.org/item/RSMUP_1955__24__84_0/)

#### Phase signs from adjoint stress pairings

The functional in the phase test can vary with \(\alpha\), which makes its value on the quadratic response accessible without evaluating that response. Let \(\ell_\alpha\) be a continuous family of equivariant functionals as above. Fix one reference \(\ell_*\) and an equivariant real linear map \(K:\mathbb C\to X\) with \(\ell_*K(z)=z\), supported in the fundamental angular mode. Suppose \(c_\alpha=\ell_\alpha K(1)\ne0\) on \(I\). The affine maps

\[
J_\alpha(w)=w+K((1-\ell_\alpha(w))/c_\alpha),
\qquad
J_\alpha^{-1}(v)=v+K(1-\ell_*(v))
\]

identify the fixed slice \(\ell_*(w)=1\) with \(\ell_\alpha(v)=1\). Equivariance gives \(\ell_\alpha K(z)=c_\alpha z\). In the Schauder map use \(\beta=\ell_\alpha B_\alpha(J_\alpha w,J_\alpha w)\), and replace the shape component by \(J_\alpha^{-1}N_\alpha(J_\alpha w)\). This maps the shape set in the fixed slice into itself under the corresponding inward bound. Compactness and the endpoint argument are unchanged, and at a fixed point the normalized physical input is \(v=J_\alpha w\).

The centers can also be chosen independently at each parameter, provided they vary continuously and satisfy \(\ell_\alpha(a_\alpha)=1\). For \(w=a_*+h\) with \(\ell_*h=0\), take \(J_\alpha(w)=a_\alpha+h-K(\ell_\alpha(h)/c_\alpha)\). Its inverse subtracts \(a_\alpha\), projects onto \(\ker\ell_*\) along the range of \(K\), and adds \(a_*\). In particular a raw center \(v_\alpha\) with \(a=\ell_\alpha(v_\alpha)\ne0\) can be normalized by \(R_{-\arg a}v_\alpha/|a|\). If \(b=\ell_\alpha B_\alpha(v_\alpha,v_\alpha)\), the phase of the resulting quadratic image is the phase of \(b/a\), since its scalar equals \(b/(a|a|)\).

For example, write \(w_{\rm phys}\) for the field before the rotation adjustment, and \(\mathcal L_\alpha\) for its free steady rotating operator. Choose a smooth complex solenoidal test \(T_\alpha\) supported in the fundamental angular mode, with
\(\int |(\mathcal L_\alpha)^*T_\alpha|/(1+|y|)<\infty\).
Set

\[
\ell_\alpha(w)=\int w_{\rm phys}\cdot\overline{(\mathcal L_\alpha)^*T_\alpha}\,dy .
\]

Choose the angular sign as above. The defining inverse for \(B_\alpha\), solenoidality of \(T_\alpha\), and integration by parts give the exact equality

\[
\ell_\alpha(B_\alpha(w,w))
=\int (w_{\rm phys}\otimes w_{\rm phys}):\overline{\nabla T_\alpha}\,dy .
\]

This calculation starts from the stress divergence, so it applies before imposing the physical solenoidal constraint on the input. For a center \(a_\alpha\) and perturbation \(h_\alpha\) in the corresponding normalized slice, the absolute change of this scalar is bounded by

\[
\bigl(2\|a_\alpha\|\|h_\alpha\|+\|h_\alpha\|^2\bigr)
\int\frac{|\nabla T_\alpha(y)|}{(1+|y|)^2}\,dy.
\]

Thus the phase signs can be tested separately using pressure-free quadratic pairings and explicit margins. The inward shape enclosure still uses the full projected stress response. On the rational trial spaces, matching the radial phase of the solenoidal test to the fundamental mode reduces the central stress pairing to the existing radial beta integrals.

A second test on the same angular mode detects a shape mismatch even when the first phase vanishes. Write \(a_i=\ell_i(v)\) and \(b_i=\ell_i(B_\alpha(v,v))\), where \(\ell_1\) is the slice functional and both functionals have the same rotation character. Let \(w=R_{-\arg a_1}v/|a_1|\), so \(\ell_1(w)=1\). For \(a_1b_1\ne0\) the normalized update satisfies

\[
\ell_2(N_\alpha(w)-w)=\frac{b_2}{b_1}-\frac{a_2}{a_1}.
\]

Indeed the common phase and amplitude factors cancel in each quotient. The functional \(\ell_2-c\ell_1\) has the same value on the difference for any \(c\), since \(\ell_1(N_\alpha(w)-w)=0\). Dividing the modulus of the displayed mismatch by any certified upper bound for \(\|\ell_2-c\ell_1\|\) gives a lower bound for the center displacement in the shape norm. An inward ball centered at \(w\) must have at least that radius. With solenoidal adjoint tests the four scalars are pressure-free pairings, so this necessary check can be applied before enclosing the whole inverse. A true normalized fixed point has the same quotient for every such test.

For the dimensionless pointwise norm with weight \(1+|y|\), an exact denominator bound is available for each rational test. If \(\ell_T(z)=\pi^{-2}\int z\cdot\overline{\mathcal L_\alpha^*T}\), weighted Cauchy–Schwarz and \((1+|y|)^2\ge1+|y|^2\) give

\[
\|\ell_T\|\le
\left(\pi^{-2}\int(1+|y|^2)|\mathcal L_\alpha^* T|^2\right)^{1/2},
\]

using \(\int(1+|y|^2)^{-2}\,dy=\pi^2\). For \(\ell_2-c\ell_1\) use \(T_2-\overline c T_1\). The denominator integral has the same rational beta form as the computed Hardy pairings.

There is also a necessary upper bound on the radius of a ball that satisfies a strict endpoint phase sign. Take an axisymmetric solenoidal direction \(h\) at that endpoint. Then \(\ell_1(v+\varepsilon h)=a_1\), and the first-mode functional vanishes on \(B_\alpha(h,h)\). Hence

\[
\frac{\ell_1(B_\alpha(v+\varepsilon h,v+\varepsilon h))}{a_1}
=\frac{b_1}{a_1}+\varepsilon
\frac{\ell_1(B_\alpha(v,h)+B_\alpha(h,v))}{a_1}.
\]

If the slope of its imaginary part is \(d\ne0\), the phase sign fails at \(\varepsilon=-\operatorname{Im}(b_1/a_1)/d\), whether or not the corresponding real part is positive. The normalized distance of this point to \(w\) is \(|\varepsilon|\|h\|/|a_1|\). A centered ball satisfying the strict phase sign has smaller radius. If this upper bound falls below the displacement lower bound from the second test at the same endpoint, that centered ball cannot give the Schauder proof. Both directional pairings come from the stress and a solenoidal test. This supplies a check on the proposed neighborhoods independently of bounds for the full inverse.

A real axisymmetric functional \(\ell_0\) gives a separate necessary lower radius. With \(a_0=\ell_0(v)\) and \(b_0=\ell_0(B_\alpha(v,v))\), rotations leave its value unchanged, so

\[
\ell_0(N_\alpha(w)-w)=\frac{b_0}{|b_1|}-\frac{a_0}{|a_1|}.
\]

Choose a mean solenoidal test and use the same adjoint denominator bound. On `rotation-order7-rigid-low-amplitude-fit.json`, at physical similarity frequency \(8\) and throughout the dimensionless squared lengths \([32.05938,32.05939]\), rational integration bounds the phase radius from above by \(0.301427\). The normalized mean moves by at least \(6.9798\) in the dimensionless weighted pointwise norm. The first bound uses a steady toroidal direction, and the second uses an independent steady poloidal test. The full centered ball at this endpoint cannot simultaneously preserve the phase sign and contain the normalized image of its center. A different center, or a shape set with additional constraints in the mean directions, is still possible. Reproduce this test with `python3 -B rotating_phase_pairing.py rotation-order7-rigid-low-amplitude-fit.json 8 --centered-ball-check 0 32`. [Exact phase-radius tests](rotating_phase_pairing.py)

#### A scalar mean equation with no normalization denominator

On the slice \(\ell_1(w)=1\), put \(\beta_j(w)=\ell_j(B_\alpha(w,w))\) for \(j=0,1\). Every candidate with the correct phase and shape satisfies the real polynomial equation

\[
\mathcal H(w)=\beta_0(w)-\ell_0(w)\operatorname{Re}\beta_1(w)=0.
\]

Indeed the phase equation gives \(\beta_1(w)>0\), so the scalar mean part of the shape fixed-point equation can be multiplied by \(\beta_1(w)\). This equality makes sense even near zeros of the normalization. Approximating \(\mathcal H\) does not require an interval reciprocal or a uniform lower bound on \(|\beta_1|\).

Put \(a_0=\ell_0(w_*)\), and let \(Q(w)\) denote the quadratic form \(\beta_0(w)-a_0\operatorname{Re}\beta_1(w)\). For \(w=w_*+h\),
\[
\mathcal H(w)-\mathcal H(w_*)=
Q(w_*+h)-Q(w_*)-\ell_0(h)\operatorname{Re}\beta_1(w_*+h).
\]
The first difference has a single stress test, represented by the real mean adjoint test minus \(a_0\) times the real fundamental test. If \(C_Q\) and \(C_1\) bound the \(L^1\) norms of the respective stress test gradients with weight \((1+|y|)^{-2}\), the magnitude of the change on a radius-\(r\) ball is at most
\[
C_Q(2\|w_*\|r+r^2)+\|\ell_0\|r\left(
|\operatorname{Re}\beta_1(w_*)|+C_1(2\|w_*\|r+r^2)\right).
\]
The normalization of the stress pairings is included in \(C_Q,C_1\). If this is smaller than \(|\mathcal H(w_*)|\), there is no correctly phased fixed point anywhere in that ball. This test is stronger than checking whether the image of the center lies in the ball when the estimates happen to give a positive margin. It can also be used as a separate scalar equation when correcting the mean and oscillatory fields jointly.

For a mean \(M\) and a collection of nonzero rotating modes \(V\), vary the relative wave size by writing \(M+\delta V\), \(\delta>0\). On a fixed-frequency shape, the global enstrophy pairing at zero squared length is \(p_0+\delta^2p_2+\delta^3p_3\), since the phase-average test and response can pair only on the same Fourier mode. The squared gradient norm is \(g_0+\delta^2g_2\). Thus the required squared length is
\[
\lambda(\delta)=-4\frac{p_0+\delta^2p_2+\delta^3p_3}{g_0+\delta^2g_2}.
\]
The input fundamental pairing of the shape is \(\delta(A_D+\lambda A_S)\), where the subscripts are diffusion and similarity drift. The output fundamental pairing is \(\delta(B+\delta C)\), with \(B\) from interactions with the mean and \(C\) from interactions between nonzero modes. The first phase test is therefore a real polynomial of degree at most four after multiplying by the positive enstrophy denominator:
\[
\operatorname{Im}\left[(B+\delta C)
\overline{\left(A_D(g_0+\delta^2g_2)-4A_S(p_0+\delta^2p_2+\delta^3p_3)\right)}\right]=0.
\]
For a root with positive real response, the mean equation can be imposed as
\[
(b_{00}+\delta^2 b_{02})|A_D+\lambda A_S|^2
-a_0(\lambda)\operatorname{Re}\big[(B+\delta C)\overline{(A_D+\lambda A_S)}\big]=0.
\]
Here \(a_0\) is affine in \(\lambda\), and \(b_{00},b_{02}\) are the mean and wave contributions to the quadratic response. These are necessary equations and leave the shape equations on all other tests. In the rational trial ansatz the chirps cancel within each paired Fourier sector, so the coefficients also vary polynomially in frequency after fixing the phase conventions and using the same solenoidal potentials. This permits exact interval tests across a frequency interval rather than trusting a sampled change of sign.

#### Enstrophy balance and finitely many signed trace equations

At fixed frequency and squared length, write \(U_\gamma=U_0+\sum_j\gamma_j V_j\) for a finite real shape variation. The averaged enstrophy equation has the form \(D(\gamma)+\lambda G(\gamma)/4-A\,P(\gamma)=0\), where \(D=\|\Delta U_\gamma\|_2^2\), \(G=\|\nabla U_\gamma\|_2^2\) are quadratic and \(P\) is the signed cubic stretching pairing. These quantities are averaged over the period. On a region where \(P>0\), the required amplitude is \(A=(D+\lambda G/4)/P\). For any signed scalar tail output, the candidate's input trace \(L_j(\gamma)\) is affine and the free response to unit-amplitude stress gives a quadratic \(H_j(\gamma)\). The trace condition \(L_j=A H_j\) is therefore the polynomial equation

\[
P(\gamma)L_j(\gamma)-(D(\gamma)+\lambda G(\gamma)/4)H_j(\gamma)=0
\]

of degree at most four. This makes it possible to solve several poloidal and toroidal trace equations with the enstrophy amplitude eliminated and without changing the free trace operator. The remaining velocity equations, rotation phase and finite-time breakdown certificate are separate mathematical conditions. [Physical trace operators](RadialProfileCertificate.md#the-green-function-for-the-velocity-trace)

A single axisymmetric correction \(sH\) gives a two-variable system with the wave multiplier \(\delta\). Write the enstrophy length as \(\lambda=-4P(s,\delta)/G(s,\delta)\), with \(P\) cubic and \(G>0\) quadratic in the two amplitudes. Here the steady numerator is cubic in \(s\), the coefficient of \(\delta^2\) is affine in \(s\), and the coefficient of \(\delta^3\) is constant. The fundamental input pairing after removing \(\delta\) has the form \(A_{1,D}+\lambda A_{1,S}\), and its response \(B_1\) is affine in \((s,\delta)\). The steady input \(A_{0,D}(s)+\lambda A_{0,S}(s)\) has two affine factors in \(s\), and the steady response \(B_0\) is quadratic. Put \(\widetilde A_j=A_{j,D}G-4A_{j,S}P\). The positive-length candidates obey two real polynomial equations

\[
\operatorname{Im}(B_1\overline{\widetilde A_1})=0,\qquad
B_0|\widetilde A_1|^2-\widetilde A_0\operatorname{Re}(B_1\overline{\widetilde A_1})=0.
\]

The total degrees are at most four and eight. Require \(P<0\) and \(\operatorname{Re}(B_1\overline{\widetilde A_1})>0\) to retain the physical length and the positive normalization. This formulation permits an interval exclusion of a two-dimensional search domain before evaluating a full pressure inverse. For the order-seven low-amplitude checkpoint at frequency \(7.25\), a sampled phase root occurs at \(\delta\simeq2.10976\), \(\lambda\simeq24.741785\). The mean test and the second phase still disagree there. A sampled multi-start search with one localized poloidal correction did not find a concurrent root on the tested domain. This is a numerical test of a restricted two-parameter family.

### Residual tests on profiles parametrized by stress

One can enforce compactness of the trials before measuring their defects. Fix \(M>0\) and \(I\Subset(0,\infty)\), and set

\[
\mathcal K_M=\overline{\{(S,-\widetilde{\mathcal D}_S T): S\in I,\ \|T\|_{\mathcal E}\le M\}}
\quad\text{in }I\times\mathcal V.
\]

The set is compact by norm continuity and compactness of the stress response. Let \(L_k\) be a countable sequence of bounded linear tests that separates velocity fields in \(\mathcal V\). For example, enumerate integrals against vector-valued step functions of bounded support on rational boxes in phase and space. Let \(\mathcal K'\) be a closed subset of \(\mathcal K_M\) which excludes zero velocities, using a fixed lower bound on a velocity pairing or the \(\mathcal V\) norm. There is an exact adjusted profile in \(\mathcal K'\) if and only if for every \(N\) some \((S,w)\in\mathcal K'\) satisfies

\[
\max_{1\le k\le N}|L_k(F_S(w))|\le N^{-1}.
\]

For sufficiency, take a limit in the compact set. Each fixed test vanishes by continuity of the adjusted defect. The separating property then gives the full equation. Conversely an exact profile satisfies every finite set of tests. If there is no exact profile in \(\mathcal K'\), finitely many tests therefore have a strictly positive uniform residual margin. The representation of each trial as a bounded stress response supplies the compactness needed to draw a conclusion from weak tests. A series of unconstrained velocity fits with small values of finitely many tests does not supply that compactness.

### A quantitative bound on cyclic rotation orders

Let \(\mathcal A\) average the action of rotations about the vertical axis on vectors or tensors, including rotation of their components. Suppose a tensor \(T\) is invariant under rotation by \(2\pi/N\), where \(N\ge2\), and \(\mathcal A T=0\). Then for an absolute constant \(C_*\), uniformly at all periods,

\[
\|\widetilde{\mathcal D}_S T\|_{\mathcal V}
\le \frac{C_*}{N}\|T\|_{\mathcal E}.
\tag{10}
\]

Denote the rotation action by \(R(\alpha)\) and its infinitesimal generator by \(\mathcal J\). The map \(T\mapsto h^{-1}\int_0^h\alpha R(\alpha)T\,d\alpha\), with \(h=2\pi/N\), is an angular primitive of norm at most \(\pi/N\) on the zero-mean cyclic subspace. This follows by integration by parts in \(\alpha\), using periodicity and the zero mean. The primitive remains in that subspace, so applying it twice gives \(Z\) with \(\mathcal J^2Z=T\) and \(\|Z\|_{\mathcal E}\le(\pi/N)^2\|T\|_{\mathcal E}\).

Every radial truncation commutes with rotations. On a retained integral transfer \(\mathcal J^2\) to the output, where the phase has zero angular derivative. Rotation of vector components and spatial differentiation of the kernel give, in (5), a bound on the weighted integrand by

\[
C\|Z\|_{\mathcal E}\frac{\sigma^{-1}+u\sigma^{-2}+u^2\sigma^{-3}}{(1+u)^2},
\qquad \sigma=(1-u^2/r^2)^{1/2},\quad r=|y|.
\]

This uses convolution of \((\sigma+|z|)^{-p}\) for \(p=4,5,6\). For \(r\ge1\), the weight change from \(r\) in (5) to \(1+r\) costs at most two. On \(u\le r/2\), further truncate at \(u=N\). The discarded part costs \(C\|T\|_{\mathcal E}/N\) since the heat time is bounded below and the stress weight after convolution is \((1+u)^{-2}\). The displayed bound integrates to at most \(CN\|Z\|_{\mathcal E}\) on the retained part.

For \(u\ge r/2\), one has \(0<v\le 2\log 2\) and \(du=-u\,dv/2\). The direct bound before angular differentiation is \(C\sigma^{-1}\|T\|_{\mathcal E}/r\) in the \(v\) integral. If \(r\ge N\), this already gives \(C\|T\|_{\mathcal E}/N\). If \(1\le r<N\), omit \(v<(r/N)^2=\epsilon\) at cost \(C\sqrt\epsilon\|T\|_{\mathcal E}/r\). The twice differentiated integral on \(v\ge\epsilon\) costs at most \(C r\epsilon^{-1/2}\|Z\|_{\mathcal E}\), from the worst factor \(r\sigma^{-3}\) in \(v\). Both costs are at most \(C\|T\|_{\mathcal E}/N\). For \(r<1\), use the original \(v\) integral with cutoff \(\epsilon=N^{-2}\). The omitted part costs \(C\sqrt\epsilon\|T\|_{\mathcal E}\), and the differentiated part costs \(C\epsilon^{-1/2}\|Z\|_{\mathcal E}\), since \(u\le e^{-v/2}\). This completes (10).

For an exact invariant profile \(w\) with \(\|w\|_{\mathcal V}\le C\), set \(w_0=\mathcal Aw\), \(w'=w-w_0\). The tensor \((I-\mathcal A)(w\otimes w)\) has norm at most \(4C\|w'\|_{\mathcal V}\), since the axisymmetric stress \(w_0\otimes w_0\) is annihilated and \(\|I-\mathcal A\|\le2\). Applying (10) to the equation for \(w'\) forces \(w'=0\) whenever \(N>4 C C_*\). The known axisymmetric Type I theorem then forces \(w=0\). Thus the maximum cyclic order grows at most linearly with the envelope constant, uniformly in the period. The constant \(C_*\) has yet to be evaluated for the order-19 candidates. [Axisymmetric reduction](ProfileTail.md#a-uniform-gap-from-axisymmetry) · [Koch, Nadirashvili, Seregin and Šverák, Theorem 6.1](https://arxiv.org/pdf/0709.3599)

### A direct short-period bound

If \(T\) has zero temporal mean, then for another absolute constant \(C_{**}\),

\[
\|\widetilde{\mathcal D}_S T\|_{\mathcal V}\le C_{**}\min(1,\sqrt S)\|T\|_{\mathcal E}.
\tag{11}
\]

Retain \(v\ge\varepsilon\) and \(u=|y|e^{-v/2}\le L\). The discarded cost is \(C(\sqrt\varepsilon+L^{-1})\|T\|_{\mathcal E}\). For \(u>L\) this uses the two radial ranges in (10), with the upper range only present for \(r>L\). The temporal primitive \(Z(\theta)=\int_0^1\alpha T(\theta+\alpha)\,d\alpha\) has \(\partial_\theta Z=T\) and \(\|Z\|_{\mathcal E}\le\|T\|_{\mathcal E}/2\). Along the shifted phase inside the stress response, \(T=-S\partial_v Z\). Integrate this derivative by parts over the retained interval in \(v\). The lower endpoint term is bounded by \(C\varepsilon^{-1/2}\|Z\|_{\mathcal E}\) before multiplication by \(S\), and the upper endpoint at infinity vanishes for each fixed radius. When differentiating the scaled kernel \(a\nabla\mathcal O_{1-e^{-v}}(a y-z)\), the derivative of \(a\) is bounded by the original pointwise kernel integral. The heat-time derivative has convolution bound \(C e^{-v}\sigma^{-3}(1+u)^{-2}\) before multiplication by \(a\), by the Gaussian derivative formula. Its weighted integral is at most \(C\varepsilon^{-1/2}\), since \((1+|y|)a(1+u)^{-2}\le C\) and \(\int_\varepsilon^\infty e^{-v}(1-e^{-v})^{-3/2}dv\le C\varepsilon^{-1/2}\). The derivative of \(ay\) contributes \(u\nabla^2\mathcal O_{1-e^{-v}}\). Its convolution bound in (10) integrates to \(C\log(2+L)\) for \(u\le r/2\) and to \(C\log(2/\varepsilon)\) on the upper radial range. This bounds the retained integral by \(CS[\varepsilon^{-1/2}+\log(2+L)+\log(2/\varepsilon)]\|T\|_{\mathcal E}\). Choose \(\varepsilon=S\) and \(L=\max(2,S^{-1/2})\) for \(S<1\). For \(S\ge1\) use the full pointwise envelope bound.

Writing \(\mathcal A\) now for temporal averaging, the same quadratic estimate gives \(\|(I-\mathcal A)(w\otimes w)\|_{\mathcal E}\le4C\|(I-\mathcal A)w\|_{\mathcal V}\). Hence an exact profile with \(4CC_{**}\sqrt S<1\) must be steady in phase. Its Type I envelope puts the steady profile in \(L^4\), so Tsai's Liouville theorem gives zero. This recovers the unrotated small-period exclusion from a stress estimate and gives a sufficient period threshold of order \(C^{-2}\) for large envelope bound \(C\). It leaves periods above that threshold open. [Tsai's backward self-similar theorem](https://personal.math.ubc.ca/~ttsai/publications/leray.pdf) · [Pineau–Vicol, Theorem 1.6](https://arxiv.org/html/2607.09619v2)

The power \(S^{1/2}\) in (11) is sharp for general pointwise-bounded stresses. In physical phase coordinates take \(T_S(\theta,z)=e^{2\pi i\theta}T_0(z/\sqrt S)\) for a smooth compactly supported symmetric tensor \(T_0\). Its stress envelope remains bounded as \(S\to0\). At \((\theta,y)=(0,0)\), put \(v=St\) and divide the response by \(\sqrt S\). By heat scaling it converges to

\[
\int_0^\infty e^{-2\pi i t}(\nabla\mathcal O_t*T_0)(0),dt .
\]

For \(St\le1\), the rescaled heat time \((1-e^{-St})/S\) is comparable to \(t\). The integrable bounds are \(Ct^{-1/2}\) near zero from the kernel \(L^1\) norm and \(Ct^{-2}\) for large \(t\) from the compact source. The tail \(St>1\) is \(O(S)\) from the kernel size \(O(S^2)\) and the dilation \(e^{-St/2}\). The limiting operator has Fourier multiplier \((2\pi i+|\xi|^2)^{-1}\mathbb P(\xi)i\xi\cdot\), which is nonzero on symmetric tensors. Hence a compact smooth source and a fixed real phase can be chosen so that a component of the displayed integral is nonzero. The change of phase preserves the weighted pointwise norms, so the same exponent is sharp in the adjusted coordinates.

### Solving the discarded temporal modes by contraction

Use the real subspace of Fourier sequences satisfying \(w_{-n}=\overline{w_n}\), with norm \(\sum_n e^{\sigma|n|}\|(1+|y|)w_n(y)\|_\infty\) for any fixed \(\sigma\ge0\). Use the same sum with weight \((1+|y|)^2\) in space for tensor sequences. The stress product is bounded by the product of the velocity norms, using convolution of the sequences and submultiplicativity of the exponential weight. This is the same Fourier algebra principle used in validated periodic-orbit calculations on the torus. The spatial part here is on the whole space and includes the trace. [van den Berg, Breden, Lessard and van Veen](https://arxiv.org/abs/1902.00384)

The adjusted response acts diagonally in \(n\). For \(n\ne0\), (11) bounds its single-mode operator norm by \(C_{**}\min(1,\sqrt{S/|n|})\): the oscillatory factor uses the effective period \(S/|n|\), with negative indices handled by conjugation. Equivalently, in the proof of (11) the primitive of that factor gives \(S/(2\pi |n|)\) before integrating the heat kernel derivative. Hence, with \(Q_N\) the projection onto \(|n|>N\),

\[
\|Q_N\widetilde{\mathcal D}_S\|\le k_N:=C_{**}\min(1,\sqrt{S_+/(N+1)})
\]

uniformly for \(S\in I\). Both sides use the Fourier sequence norms above. With \(P_N=I-Q_N\), this proves norm continuity and compactness of the operator on these spaces too. Approximate each of the finitely many retained temporal coefficients using the spatial finite-rank argument, and use \(k_N\to0\) for the rest. Each retained coefficient is the integral of the response over phase against the corresponding unit exponential and is therefore obtained by a bounded projection.

To eliminate the high equations, prescribe a low correction \(p=P_Np\) to a center \(a\), and put \(b=a+p\). Suppose \(\|b\|\le M\), \(\|Q_NF_S(b)\|\le Y\), and a radius \(r\) satisfies

\[
Y+k_N(2Mr+r^2)\le r,
\qquad 2k_N(M+r)<1.
\]

The projected equation \(Q_NF_S(b+q)=0\) for \(q=Q_Nq\) is a contraction on the closed radius-\(r\) ball, by expanding the stress around \(b\). Its unique solution there depends continuously on the prescribed low correction and period whenever these bounds hold uniformly. The remaining low equations can be checked on that solution using the phase condition and a scalar period bracket or a degree computation. This separates an explicit high-temporal estimate from the spatial verification of the low equations. No radius or bracket has been verified for the computed profiles.

One can also expand under the axial rotation action, including the action on vector and tensor components. Products then add both indices \((m,n)\), and the weighted sum with an additional factor \(e^{\sigma_a|m|}\) for \(\sigma_a\ge0\) still has the product bound. An individual sector with \(|m|\ge2\) satisfies (10) because it has zero angular mean and is invariant under rotation by \(2\pi/|m|\). Thus the same contraction applies outside the rectangle \(|m|\le M_a\), \(|n|\le N\), with \(k_N\) replaced by

\[
\max\left\{\frac{C_*}{M_a+1},\ k_N\right\}\qquad(M_a\ge1).
\]

This estimate permits the angular and temporal cutoffs to be selected independently. The low equations still contain the radial and polar spatial variables.

There is a uniform elimination of these high modes on any fixed low-mode ball. If \(b=P b\), \(\|b\|\le M\), and the chosen rectangle gives high response bound \(k\) with \(kM\le1/8\), then \(\|QF_S(b)\|le kM^2\). The radius \(r=2kM^2\) satisfies both contraction inequalities. Thus every such \(b\) has a unique high correction \(q(b,S)\) in this radius. On the complementary low equations its contribution is bounded by

\[
\|P(F_S(b+q)-F_S(b))\|\le K_I(2Mr+r^2),
\]

since \(Pq=0\). This bound tends to zero uniformly as the two cutoffs grow at fixed \(M\). It can be charged to the boundary margin in a finite degree check of the remaining equations. The spatial variables of the retained harmonics still require a separate verified approximation.

#### Uniform analyticity in adjusted phase and axial angle

An exact profile in the pointwise envelope already has exponential decay of its joint temporal and angular Fourier coefficients. An a priori Fourier sequence bound is unnecessary. Fix a positive compact period interval and a common envelope cap \(M>0\). Work in the complex versions of \(\mathcal V\) and \(\mathcal E\), with the same quadratic product bound. Use the commuting actions of axial rotation and phase translation, each parameterized by an angle of period \(2\pi\). They are isometries and the adjusted stress map is equivariant under both.

In each angle take the bounded Fourier filter \(V_N=2F_{2N}-F_N\), where \(F_N\) is Fejér averaging with multiplier \((1-|n|/N)_+\). Its norm is at most three, it fixes frequencies up to \(N\), and it vanishes on frequencies of magnitude at least \(2N\). Let \(P_N\) be the product of the two filters and \(Q_N=I-P_N\). These commute with both group actions, and \(\|P_N\|\le9\). On the response image the actions are strongly continuous by the core and trace moduli in (5)–(7). Compactness uniformly in the period interval then gives

\[
 \epsilon_N=\sup_{S\in I}\|Q_N\widetilde{\mathcal D}_S\|_{\mathcal E\to\mathcal V}\longrightarrow0.
\]

The filters converge uniformly on every compact set of functions continuous under the two actions. Uniformity in \(S\) follows from operator-norm continuity on the compact interval. Choose \(N\) so that \(\epsilon_N M\le1/200\).

For an exact profile \(w\), write \(b=P_Nw\), \(q=w-b\). Its exact equation gives \(q=-Q_N\widetilde{\mathcal D}_S((b+q)^{\otimes2})\), and \(\|q\|\le\epsilon_N M^2\). Apply the two actions to \(b\). The resulting \(\mathcal V\)-valued trigonometric polynomial has degree below \(2N\) in each angle and real-angle norm at most \(9M\). In a strip of width \(\sigma=\log(10/9)/(4N)\) in both variables it is bounded by \(10M\). For the polynomial bound in each variable multiply by the appropriate exponential of degree \(2N\), then apply the maximum principle on the unit disk to the resulting one-sided polynomial. Applying the estimate consecutively in the two variables costs at most \(e^{4N\sigma}\).

With this polynomial as \(b(z_1,z_2)\), solve the same quadratic equation for \(q(z_1,z_2)\) on the strip in the ball of supremum norm \(M\). The right-hand side has norm at most \(121\epsilon_N M^2<M\), and its Lipschitz constant is at most \(22\epsilon_N M<1\). Holomorphic iterates from zero converge uniformly on smaller strips. On real angles the genuine rotated and translated \(Q_Nw\) lies in the same ball and solves the same equation by equivariance. Uniqueness identifies it with the real restriction of the construction. Therefore the two-angle orbit of \(w\) has a holomorphic extension bounded by \(11M\) on the strip. Its Fourier coefficient norms obey \(\|w_{m,n}\|_{\mathcal V}\le11M e^{-\sigma(|m|+|n|)}\), using contours at a smaller width and taking the width up to \(\sigma\).

This supplies uniform exponential errors for discarding remote angular and temporal bands of a bounded exact profile in the adjusted variables, including in the leading trace. The strip width depends on the response compactness bounds and the envelope cap. The low equations still determine whether an exact profile exists.

For a low band \(|m|+|n|\le K\), removing modes with \(|m|+|n|>N\) changes the low stress by an even smaller amount. Set \(a=\sigma/2\) and \(C_a=\sum_{m,n}e^{-a(|m|+|n|)}\). The weighted Fourier sum \(\sum e^{a(|m|+|n|)}\|w_{m,n}\|_{\mathcal V}\) is at most \(11MC_a\). If an ordered pair with one index above \(N\) contributes to the low band, the other index has length at least \(N-K\), by the triangle inequality. Thus the sum of \(\mathcal E\) norms of the changed low stress coefficients is at most \((11MC_a)^2 e^{-a(2N-K)}\). The same estimate times the response norm gives the change in the low mild equations. For pressure-free testing of the differential equation, place both curl and divergence derivatives on fixed compact tests. Then the estimate applies to the low quadratic residual even if individual discarded profiles have large spatial derivatives. Hence a bounded exact profile cannot correct a fixed positive low-mode defect using only arbitrarily remote harmonic interactions.

The filter error \(\epsilon_N\) has a power bound directly in the pointwise spaces. The multiplier of \(I-V_N\) is zero on \(|j|\le N\), equals \(|j|/N-1\) from \(N\) to \(2N\), and is one beyond \(2N\). Denote it by \(\chi_N(j)\). The periodic convolution kernel of \(\chi_N(j)/(ij)^p\) has \(L^1\) norm \(O(N^{-p})\) for \(p=1,2\). To verify this, the sum of absolute second differences of its coefficients is \(O(N^{-p-1})\). Interpolate by the same piecewise formula on each real half-line. The integral of the absolute second derivative on the smooth pieces and the two jumps of the first derivative are \(O(N^{-p-1})\), and these bound the discrete second differences by integrating over consecutive unit intervals. Multiplying the Fourier kernel by \((1-e^{i\alpha})^2\) gives the corresponding pointwise bound \(O(N^{-p-1}|\alpha|^{-2})\) for \(0<|\alpha|\le\pi\). For \(|\alpha|\le N^{-1}\), the kernel for \(p=2\) is bounded by the absolute sum \(O(N^{-1})\), while the one for \(p=1\) is bounded by applying \(I-V_N\) to the bounded sawtooth primitive. Integrating these two bounds yields the asserted \(L^1\) estimates.

In the angular proof of (10), use this twice integrated angular high filter in place of the cyclic primitive. Its norm is \(O(N^{-2})\). The same truncations and kernel derivatives give \(\|(I-V_N^{\rm ang})\widetilde{\mathcal D}_S\|\le C/N\) for all periods. In the temporal proof of (11), the once integrated high filter has norm \(O(N^{-1})\). The integration by parts consequently has the factor \(S/N\), and choosing the cutoffs for that factor gives \(\|(I-V_N^{\rm time})\widetilde{\mathcal D}_S\|\le C\min(1,\sqrt{S/N})\). The filters have bounded norms on both pointwise spaces, so the undifferentiated estimates retain their original bounds up to absolute factors. Decompose \(I-P_N=(I-V_N^{\rm ang})+V_N^{\rm ang}(I-V_N^{\rm time})\) and use covariance of the response. Thus

\[
 \epsilon_N\le C\left(N^{-1}+\min(1,\sqrt{S_+/N})\right).
\]

The common strip width in the two angles can therefore be chosen at least \(c/(1+M+M^2S_+)\), with an absolute \(c>0\) from the kernel bounds. This power bound does not require separate Fourier sequence regularity of the input stress.

The separate filters give two direct exclusions for spectral gaps. If every nonaxisymmetric mode has \(|m|\ge2N\), write \(w=w_0+w'\) with \(w_0\) the axial average. Then \((I-V_N^{\rm ang})w=w'\), and the same filter annihilates the stress \(w_0^{\otimes2}\). Since \(\|w_0\|\le M\) and \(\|w\|\le M\), the exact equation gives \(\|w'\|\le(2CM/N)\|w'\|\). For \(N>2CM\) this forces an axisymmetric exact profile, which vanishes by the axisymmetric Liouville theorem in this envelope. Thus the low angular requirement holds even if the allowed angular orders have no common divisor. The temporal argument uses the steady phase average and the bound \(C\min(1,\sqrt{S/N})\). If there are no nonsteady modes of magnitude below \(2N\) and the analogous product with \(2M\) is less than one, the profile is steady and vanishes. For this reason a bounded nonzero exact profile needs nontrivial low angular and nontrivial low temporal modes, regardless of the arithmetic spacing of its other frequencies.

#### A closed equation for the retained bands in the pointwise space

The bounded filters also give an elimination equation on the full pointwise space. Let \(P\) be a product of the two finite Fourier filters above, \(Q=I-P\), and \(\epsilon\) a uniform bound on \(\|Q\widetilde{\mathcal D}\|\) over the chosen parameters. For a prescribed \(b\) in the range of \(P\), with \(\|b\|\le M\) and \(\epsilon M\le1/8\), solve

\[
 q=-Q\widetilde{\mathcal D}((b+q)^{\otimes2})
\]

in the ball of radius \(r=2\epsilon M^2\). The image is in the ball by \(\epsilon(M+r)^2\le r\). The contraction factor is \(L=2\epsilon(M+r)<1\). For fixed parameters the correction has Lipschitz constant at most \(L/(1-L)\) as a function of \(b\) on the prescribed ball. The remaining exact equation is

\[
 b+P\widetilde{\mathcal D}((b+q(b))^{\otimes2})=0.
\]

Adding the two equations gives a full fixed point. Conversely an exact fixed point with these bounds on \(b=Pw\) and \(q=Qw\) supplies the same reduced solution by uniqueness. This construction only uses \(P+Q=I\) and admits the uniformly bounded Fejér filters even though they are not projections. The remaining spatial variables have the same compact-response approximation as before.

The correction is differentiable in real period and rotation parameters when the modal response kernels satisfy the first-moment bound described below. For fixed \(b\), its holomorphic two-angle extension is obtained by the same contraction on a reduced strip, increasing the norm cap for \(b\) by a factor strictly less than two and choosing the filter error smaller if necessary. The stresses of the corrected profile then have uniform exponential Fourier envelopes. On a fixed such stress the parameter derivative of the response is given by differentiating each modal kernel. The derivative is uniformly bounded per mode by a constant times \(1+|m|+|n|\) on a compact positive period bracket, so the resulting sum converges absolutely. To differentiate \(q\), subtract its two equations at neighboring parameter values. The term linear in the difference of the two corrections has norm at most \(L<1\) and tends in operator norm to the linearization by norm continuity of the response. The remaining difference quotient is the response derivative on the fixed analytic stress. Inverting the first term by a Neumann series gives the derivative of \(q\) in the pointwise norm. This provides a reduced derivative for a validated Newton method once a center and a spatial inverse enclosure are available.

### Allowing a rotation in the similarity symmetry

The whole-space breakdown implication also accepts profiles periodic up to a rotation. Let \(G_\gamma f(y)=R_\gamma f(R_{-\gamma}y)\), with the corresponding action on tensors, and write the physical similarity profile as \(W(s)=G_{\alpha s}V(s/S)\) for \(V\) periodic on the unit circle. Rotational covariance of the heat kernel and projection gives the stress response for \(V\) by inserting \(G_{-\alpha v}\) at the input of the original phase-shifted integral. In the cylindrical Fourier convention \(e^{im\phi+2\pi in\theta}\), its multiplier in \(v\) is \(e^{-i\nu v}\), where \(\nu=2\pi n/S-m\alpha\). [Rotation allowed in the whole-space theorem](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

In the common pointwise coordinates use both the phase change \(\theta\mapsto\theta+\tau(|y|)/S\) and the rotation \(G_{\alpha\tau(|y|)}\). The resulting modal kernel multiplier is

\[
\exp\big(i\nu[\tau(|y|)-v-\tau(|z|)]\big).
\]

This is exactly the radial phase factor used in the unrotated bounds, with \(2\pi n/S\) replaced by \(\nu\). On a single mode the operator is Lipschitz in \(\nu\). The difference of its exponential factors is bounded by \(|\nu-\nu'|\,|\tau(|y|)-v-\tau(|z|)|\). The weighted absolute integral of the latter factor times the heat kernel derivative is uniformly finite, by the short-time first-moment bound in the period-modulus proof and the long-time estimate (8). The high-frequency primitive in (11) yields \(C\min(1,|\nu|^{-1/2})\) for \(\nu\ne0\), and the angular estimate (10) yields \(C_*/|m|\) for \(|m|\ge2\) regardless of \(\nu\). Thus on compact parameter sets with \(S\le S_+\) and \(|\alpha|\le A_+\), large \(|m|\) is controlled by the angular estimate. On \(|m|\le M_a\), one has \(|\nu|\ge 2\pi|n|/S_+-M_a A_+\), so sufficiently high temporal modes are controlled too. Near cancellation between rotation and temporal frequency is retained among the low equations. The same product bounds and tail contraction apply in the joint Fourier sequence space.

In the special case that \(V\) is steady in the rotating frame, \(\alpha\) is the sole frequency to determine and the spatial rotational phase replaces the temporal phase condition. The similarity solution is then periodically rotating for any chosen \(S>0\), with rotation \(R_{\alpha S}\). A nonzero fixed point with this structure and the Type I envelope supplies the hypothesis of the whole-space breakdown theorem. Known Liouville results exclude sufficiently small and sufficiently large \(|\alpha|\) in terms of the envelope bound. Intermediate rates remain a target for the reduced computation. [Pineau–Vicol, Theorem 1.4](https://arxiv.org/html/2607.09619v2)

The short-period estimate also gives a direct large-rotation bound on this steady subspace. For a mean-free stress take the primitive of its axial rotation action over the full angle \(2\pi\). In the integral the shift is a rotation by \(-\alpha v\), in place of the shift of unit phase by \(-v/S\). Transferring the derivative in \(v\) therefore gives the same proof as (11) with \(S=2\pi/|\alpha|\), uniformly over steady stresses in the pointwise envelope norm. For an exact steady rotating profile of envelope \(C\), subtract its angular mean as in (10). The nonaxisymmetric part vanishes if \(4CC_{**}\sqrt{2\pi/|\alpha|}<1\) and \(|\alpha|\ge2\pi\). The remaining axisymmetric velocity vanishes by the axisymmetric theorem. This gives a sufficient large-rotation threshold of order \(C^2\) for large envelope constant \(C\).

#### Pointwise angle and phase bounds with rotation

The analyticity argument also applies to the rotationally periodic problem, using different cutoffs \(N_a,N_t\). The angular high filter still gives a response bound \(C/N_a\). Angular derivatives are transferred to the spatial kernel by covariance, and the additional rotations are isometries. For the temporal high filter, first restrict to the angular output of \(V_{N_a}^{\rm ang}\), of degree below \(2N_a\). Let \(T\) denote the stress after this angular filter and the temporal high filter. On this subspace the norm of the angular generator \(\mathcal J\) is \(O(N_a)\), by the trigonometric polynomial estimate and Cauchy's derivative formula. The temporal primitive \(H^{-1}=\partial_\theta^{-1}\) has norm \(O(N_t^{-1})\) on the high subspace. To define it there, insert the filter \(I-V_{\lfloor N_t/2\rfloor}^{\rm time}\), identically one on the retained high frequencies, in the primitive kernel proved above.

The generator of the combined translation and rotation is \(S^{-1}H+\alpha\mathcal J\) in the group convention giving \(\nu\) above. It is invertible on this subspace by the convergent Neumann series for \(I+S\alpha H^{-1}\mathcal J\) whenever \(N_t\ge C_0S_+ A_+ N_a\), with a sufficiently large absolute \(C_0\). The resulting primitive has norm at most \(CS/N_t\). Integrating against the combined shift in \(v\) now gives the temporal estimate \(C\min(1,\sqrt{S/N_t})\), using the same heat cutoffs as (11). The projection onto the angular band is bounded in the pointwise spaces. Consequently the product filter has small residual-response norm with \(N_a\) of order \(1+M\) and \(N_t\) of order \(1+M^2S_++S_+A_+(1+M)\), up to sufficiently large absolute factors.

Apply the holomorphic fixed-point argument with strip widths proportional to \(N_a^{-1}\) and \(N_t^{-1}\) in the two angles. The polynomial part grows at most by \(e^{2N_a\sigma_a+2N_t\sigma_t}\). The shifted full profile is then uniformly bounded and analytic on these strips, and its modal norms decay like \(e^{-\sigma_a|m|-\sigma_t|n|}\). This controls high modes in the rotation-periodic problem without requiring an a priori sequence bound or omitting low near-resonances.

#### Every sufficiently short rotation-period is rigid at bounded envelope

Fix an envelope cap \(M\). For some \(S_0(M)>0\), any bounded exact unforced similarity profile with a relative period \(0<S<S_0(M)\) is a steady profile in some frame rotating at a constant speed. This conclusion concerns the profile itself at its positive period. It follows by combining two uses of the response estimates.

Let \(\vartheta=\alpha S\) be the rotation angle of one period, represented in \([-\pi,\pi]\). Choose large fixed angular and temporal cutoffs depending only on \(M\) so the product high filter of the rotated response has norm at most \(1/(8M)\) for \(S\le1\). This is possible by the pointwise bounds above, since \(S|\alpha|\le\pi\). Let \(K\) be an upper bound on the number of modes in the finite rectangle passed by the product filter. For each noncentral retained mode put \(d_{m,n}=|2\pi n-m\vartheta|\). Its response norm is bounded by \(C\min(1,\sqrt{S/d_{m,n}})\) when \(d_{m,n}>0\). If all these numbers exceeded \((8MCK)^2S\), their low-filter response would have total norm less than \(1/(8M)\), using the sum of the norms of the modes. Thus the full response away from the joint angular and temporal average would have norm at most \(1/(4M)\).

For an exact profile write \(w=w_0+w'\), with \(w_0\) its joint average. The response commutes with these averages, and \(w_0^{\otimes2}\) has only the central mode. Since \(\|w^{\otimes2}-w_0^{\otimes2}\|\le2M\|w'\|\), the last operator bound would give \(\|w'\|\le\|w'\|/2\). The remaining profile would be axisymmetric and steady and therefore zero. Consequently a nonzero profile must have a retained noncentral pair with \(d_{m,n}\le C(M)S\). For sufficiently small \(S\) this pair has \(m\ne0\), since \(m=0,n\ne0\) gives \(d_{m,n}\ge2\pi\).

Write \(j=|m|\). Replace the period by \(S'=jS\) and the angle by \(\vartheta'=j\vartheta-2\pi\operatorname{sgn}(m)n\), which gives the same physical relative-period relation. Now \(S'\le C(M)S\) and \(|\vartheta'|\le C(M)S\). Define \(\alpha'=\vartheta'/S'\). For the nonsteady temporal response, split off the high angular band as before. Its norm is bounded by \(2C/N_a\), including the norm of removing the temporal average. In the low angular band and on every nonzero temporal mode, use the ordinary bounded temporal primitive in place of the high-temporal primitive. The Neumann-series condition is then \(C|\alpha'|S' N_a<1/2\), which holds for small \(S\) because \(|\alpha'|S'=|\vartheta'|\). The integration by parts gives \(O(\sqrt{S'})\) for the response on this nonsteady part of the angular band.

Choose the fixed \(N_a\) large enough, then take \(S\) small enough that the sum of the two nonsteady response bounds is below \(1/(2M)\). Subtracting the temporal average in the exact quadratic equation now forces the nonsteady velocity to vanish by the same \(2M\) product estimate. Undoing the spatial and phase adjustments leaves a steady field in the frame rotating with speed \(\alpha'\). Thus a search for sufficiently short genuinely time-dependent orbits above this rotating class can be excluded at any fixed envelope cap. The existence of a nonzero rigidly rotating profile at the allowed rates remains open.

For the instantaneous half-turn symmetry of the figure-based trial there is a shorter quantitative exclusion. The half-turn \(R_*\) conjugates each axial rotation to its inverse. If \(W(s+S)=G_\vartheta W(s)\) and both slices are invariant under \(R_*\), then \(W(s)\) is invariant under \(G_{2\vartheta}\) for every \(s\). Applying the relative-period relation twice therefore gives \(W(s+2S)=W(s)\), at every rotation angle. The absolute short-period exclusion (11) yields \(S\ge c/(1+M)^2\) for a nonzero profile, with an absolute \(c>0\). In addition an irrational value of \(\vartheta/\pi\) gives full axial symmetry and hence zero. If \(\vartheta/\pi=p/q\) in lowest terms, the field has at least cyclic symmetry of order \(q\), so (10) gives \(q\le C(1+M)\). The period threshold applies to the half-turn-symmetric counterrotating class. The constants have not been evaluated against the reported profile.

Pineau and Vicol's Liouville theorem for rigid rotation excludes sufficiently small and sufficiently large rotating speeds at a fixed envelope. Their rotated discrete result assumes restrictions on both the period and the speed. The exact short-period reduction above locates the remaining small-period possibilities in the intermediate-speed rigid class. [Pineau–Vicol, Theorems 1.4 and 1.7](https://arxiv.org/html/2607.09619v2#S1.SS4)

#### The reciprocal envelope follows from the two temporal and critical caps

For exact relative-periodic profiles with periods bounded above, the reciprocal-distance envelope follows uniformly from common bounds on \(\|U(s)\|_\infty\) and \(\|U(s)\|_{L^{3,\infty}}\). The hypotheses here concern smooth unforced whole-space mild profiles and their canonical pressures. The physical solutions satisfy \(\|u(t)\|_\infty\le M_\infty(-t)^{-1/2}\) and \(\|u(t)\|_{L^{3,\infty}}\le M_3\). On every fixed ball the layer distribution estimate

\[
 \int_{B_R}|u(t)|^3\le
 C M_3^3\left(1+\log_+\frac{C M_\infty R}{M_3\sqrt{-t}}\right)
\]

is integrable near zero. The local pressure \(L^{3/2}\) power has the same bound up to a constant, by the Riesz estimate on a larger ball and the weak \(L^3\) estimate on exterior shells. The smooth local energy inequality then gives finite local gradient dissipation up to zero. Thus the physical pair is suitable locally on bounded cylinders up to its terminal time, without a global finite-energy assumption.

Seregin's local weak \(L^3\) result permits only finitely many terminal singular points on each compact interior spatial set. A nonzero terminal singular point of an exact relative-periodic solution would generate infinitely many distinct singular points in a neighborhood of the origin, by repeated inward scaling and rotation. Consequently the physical flow is bounded up to time zero near each nonzero point. In particular it is bounded on a compact annulus away from zero for times sufficiently near zero. Repeating the relative period maps any sufficiently large similarity point \((s,y)\) to such a physical annulus. The product \(|y||U(s,y)|\) equals \(|x||u(t,x)|\) at the mapped point. This proves the reciprocal envelope for an individual exact profile. [Seregin, Theorem 1.2](https://arxiv.org/pdf/1906.06707)

For uniformity, suppose profiles with \(0<S_j\le S_+\) and the two common caps have unbounded reciprocal-envelope constants. Their underlying physical flows have locally smooth subsequential limits on compact negative-time slabs by bounded mild smoothing and canonical pressure convergence. The log bound above gives uniform integrability of the local \(L^3\) mass near zero. It also gives uniform integrability of the local pressure \(L^{3/2}\) power. Pressure convergence on a fixed negative slab follows by splitting the Riesz integral into a local \(L^{3/2}\) calculation and an exterior part \(O(M_3^2/R^2)\) after a large-radius cutoff \(R\). Thus convergence of velocity in local spacetime \(L^3\), and of pressure in local \(L^{3/2}\), extends up to zero.

Take a subsequence with \(S_j\to S_*\) and convergent rotation angles. If \(S_*>0\), the limiting profile has that relative period by local convergence. If \(S_*=0\) and the time-zero similarity slice is nonzero, the angular quotient argument for one-slice recurrence gives a rigid rotating limit, using only the weak \(L^3\) and boundedness caps in that argument. If the slice is zero, the physical limit is zero from that slice forward by bounded mild uniqueness. In every case the limiting flow is regular away from its similarity origin at the physical terminal time. The compact annulus \(1\le |x|\le e^{S_+/2}\) therefore admits a finite cover by cylinders where the limiting scale-normalized \(L^3\) velocity and \(L^{3/2}\) pressure norms are below the suitable-solution regularity threshold. For the pressure, boundedness of the velocity on a larger regular cylinder and the exterior weak \(L^3\) bound give a uniform local \(L^2\) bound, so its normalized \(L^{3/2}\) integral tends to zero as the chosen cylinder shrinks. Strong convergence gives the same regularity bounds on smaller cylinders for the sequence. [One-slice angular quotient](RadialVelocityRegularity.md#a-rigid-tangent-profile-from-an-approximate-one-slice-recurrence) · [Interior regularity criterion, Seregin, Proposition 4.1](https://arxiv.org/pdf/1906.06707)

An unbounded sequence of ratios \(|y_j||U_j(s_j,y_j)|\) requires \(|y_j|\to\infty\) by the common velocity cap. Use a suitable number of relative periods to map these points to \((t_j,x_j)\) in the fixed annulus, with \(|t_j|=|x_j|^2/|y_j|^2\to0\). Their physical velocities would then be unbounded there, contradicting the uniform cylinder bounds. The claimed uniform reciprocal envelope follows. Combining it with the exact short-period reduction gives a positive threshold depending only on the two caps, below which an exact relative-periodic profile in this larger class is rigidly rotating.
