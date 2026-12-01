# A spherical pole obstruction for rational similarity profiles

Consider a smooth solution of the unforced unit-viscosity similarity equations on \(\mathbb R^3\) and a time interval in similarity time \(s\),

\[
\partial_s U+\tfrac12 U+\tfrac12 y\cdot\nabla U-\Delta U+(U\cdot\nabla)U+\nabla P=0,
\qquad \operatorname{div}U=0.
\]

Suppose \(U=A_0(y,s)/(1+y\cdot y)^p\) with a fixed integer \(p\ge0\), a real polynomial vector \(A_0\) in \(y\) with differentiable coefficients in \(s\), and a fixed spatial parity \(U(-y,s)=\pm U(y,s)\). If \(U(y,s)\to0\) at spatial infinity at each \(s\), then \(U=0\). A simple pole is impossible even without the parity assumption. This collects a restriction on exact finite rational trial spaces. The result uses the geometry of the complex pole and applies without assumptions on the size or similarity time dependence of the profile.

## The leading coefficient on the complex quadric

Fix a time and extend the rational velocity to complex coordinates, using the bilinear dot product. Let \(Z=1+y\cdot y\) and \(\Sigma=\{Z=0\}\). The physical divergence identity extends as a rational identity. Its leading coefficient at order \(Z^{-p-1}\) gives \(dZ(A_0)=0\) on \(\Sigma\) for \(p>0\). Near \(\Sigma\), take the analytic extension

\[
A=A_0-\frac{y(y\cdot A_0)}{y\cdot y},\qquad U=Z^{-p}A+Z^{-p+1}B .
\]

Here \(A\) is tangent to every nearby level of \(Z\), equals \(A_0\) on \(\Sigma\), and \(B\) is analytic near \(\Sigma\). The remaining divergence equation at order \(Z^{-p}\) gives

\[
\operatorname{div}A=(p-1)dZ(B)\quad\text{on }\Sigma.
\]

The convection has no term of order \(Z^{-2p-1}\). At order \(Z^{-2p}\) its coefficient is \(\nabla_A A-p\,dZ(B)A\), using \(A\cdot\nabla Z=0\) in the first advecting factor. At order \(Z^{-p-2}\) the coefficient of \(-\Delta U\) is \(4p(p+1)A\), since \(\nabla Z\cdot\nabla Z=-4\) on \(\Sigma\). The time and drift terms have pole order at most \(p+1\).

The momentum equation gives a rational representative for \(\nabla P\). Its curl vanishes as a rational identity because it vanishes on real space. For a rational curl-free vector with leading coefficient \(G\) at order \(Z^{-q}\), \(q>0\), the coefficient of its curl at order \(Z^{-q-1}\) gives \(\nabla Z\times G=0\) on \(\Sigma\). The tangential part of the leading pressure gradient therefore vanishes. In applying this to the momentum equation one can use \(q=\max(2p,p+2)\) as an upper bound for the pole order. The conclusion also holds if the coefficient at that order is zero.

For \(p=1\) the sole tangential term at order \(Z^{-3}\) is \(8A\), so \(A_0\) vanishes on \(\Sigma\). For \(p\ge2\), write \(\nabla_A^\Sigma A\) for the tangential part of the ambient derivative. The highest tangential equation is

\[
\nabla_A^\Sigma A-\frac{p}{p-1}(\operatorname{div}A)A+mathbf 1_{p=2}\,24 A=0\quad\text{on }\Sigma.
\tag{1}
\]

## Focusing on the imaginary sphere

Restrict to the compact real sphere embedded by \(y=i x\), \(x\in S^2\). For odd parity \(A(ix)=i a(x)\) with \(a\) real and tangent. The extension of \(a\) to nearby real spheres is tangent to them, so its ambient divergence restricts to its sphere divergence. The chain rule thus gives \(\operatorname{div}A(ix)=\operatorname{div}_{S^2}a(x)\), and the tangent derivative in (1) becomes \(i\nabla^{S^2}_a a\). Consequently

\[
\nabla^{S^2}_a a-\frac{p}{p-1}(\operatorname{div}_{S^2}a)a+\mathbf 1_{p=2}\,24a=0.
\tag{2}
\]

For even parity \(A(ix)=a(x)\) is real and tangent. The derivative and divergence terms in (1) both acquire the factor \(-i\) by the chain rule. If \(p=2\), the real part is \(24a=0\). If \(p>2\), equation (2) follows with its last term zero.

On the open set where \(a\ne0\), let \(f=|a|\) and \(v=a/f\). The component of (2) orthogonal to \(v\) gives \(\nabla_v v=0\), so the unit-speed trajectories of \(v\) are great-circle arcs. Put \(\kappa=\operatorname{div}_{S^2}v\). The component along \(v\), using \(\operatorname{div}a=v(f)+\kappa f\), gives

\[
v(f)+p\kappa f=24\mathbf 1_{p=2}.
\]

Along such a trajectory the curvature-one equation is \(v(\kappa)=-1-\kappa^2\). Indeed, choose the oriented unit normal \(w\) to \(v\) in the tangent plane. Then \(\nabla_v w=0\), \(\nabla_w v=\kappa w\), and \([v,w]=-\kappa w\). The curvature identity tested against \(w\) gives \(v(\kappa)+\kappa^2=-1\).

Start at a point with \(f(0)>0\) and define \(j(t)=\cos t+\kappa(0)\sin t\). Up to the first positive zero \(t_*\) of \(j\), the curvature equation gives \(\kappa=j'/j\) along the arc, and the speed equation gives

\[
f(t)j(t)^p=f(0)+24\mathbf 1_{p=2}\int_0^t j(\tau)^p\,d\tau.
\]

The numerator remains positive. The arc cannot reach a zero of \(a\) at a time strictly before \(t_*\), since this formula would give a positive limiting speed there and the smooth unit field would extend across that time. It therefore reaches times arbitrarily close to \(t_*\), at which the speed is unbounded. This contradicts the smoothness of \(a\) on the compact sphere. Thus \(A(ix)=0\) on \(S^2\).

## Removing the denominator

Each polynomial coefficient of \(A_0(i x,s)\) that vanishes on the real unit sphere is divisible by \(1-x\cdot x\) over \(\mathbb C\). To see this, divide as a polynomial in \(x_3\) by \(x_3^2-(1-x_1^2-x_2^2)\). Substituting the two real roots on the open disk \(x_1^2+x_2^2<1\) forces both coefficients of the linear remainder to vanish. The same fixed division applies at every time and preserves differentiability of the coefficients. Hence \(A_0(y,s)\) is divisible by \(Z\), and the pole order can be lowered successively. The resulting velocity is polynomial in space and must vanish by the assumed decay.

## A positive-definite quadratic denominator

The same conclusion holds for \(Z=1+y^{\mathsf T}D y\) with any real symmetric positive-definite matrix \(D\). Use the analytic tangent projection along \(\nabla Z\) near the imaginary ellipsoid \(S=\{x^{\mathsf T}D x=1\}\). The quantity \(h(x)=|\nabla_x(1-x^{\mathsf T}D x)|\) is bounded above and below by positive constants on \(S\), and \(\nabla Z(ix)\cdot\nabla Z(ix)=-h(x)^2\). Thus a simple pole still has a nonzero tangential viscous coefficient wherever its leading vector is nonzero. At pole order two the term \(24A\) in (1) becomes \(6h^2 A\).

The divergence of an ambient field \(a\) tangent to neighboring level sets of \(F=1-x^{\mathsf T}D x\), restricted to \(S\), is \(\operatorname{div}_S a-a(\log h)\). Indeed the normal derivative in the ambient divergence is \(\langle\nabla_n a,n\rangle=-\langle a,\nabla_n n\rangle\), with \(n=\nabla F/|\nabla F|\) and \(\nabla_n n=\nabla_S\log h\). As before, the tangential equation forces the unit field \(v\) to follow geodesics, and the speed satisfies

\[
v(f)+p(\kappa-v(\log h))f=6h^2\mathbf 1_{p=2}\qquad\text{for odd parity}.
\]

For even parity the pole-order-two coefficient vanishes by its real part. At higher orders the equation has zero right-hand side for either parity. The Gaussian curvature \(K\) of \(S\) has a positive lower bound \(K_0\), since its second fundamental form is definite and \(S\) is compact. On a geodesic, \(\kappa'= -K-\kappa^2\). Write \(\kappa=j'/j\), where \(j''+Kj=0\), \(j(0)=1\) and \(j'(0)=\kappa(0)\). The first positive zero of \(j\) occurs in finite time. Otherwise \((\arctan(\kappa/\sqrt{K_0}))'\le-\sqrt{K_0}\) on the entire forward arc, although the arctangent is bounded below. Now \((j/h)^p\) is the integrating factor for the speed equation. The integrated numerator is positive and the factor tends to zero at the first positive zero of \(j\). The same extension argument along the nonzero geodesic again contradicts bounded speed. Finally the linear change \(x\mapsto D^{1/2}x\) reduces polynomial divisibility on the real ellipsoid to the sphere case.

The single-ellipsoid argument permits differentiable time dependence of the quadratic form and of a real center of the ellipsoid, with parity imposed about that center at each time. Differentiating the denominator in time raises the pole order by at most one, still below the viscous or convective order used in the proof. At every fixed time use complex coordinates relative to the real center. Polynomial division by the quadratic denominator can be made in one fixed coordinate, since its leading quadratic coefficient stays positive and differentiable. The reduced representation therefore has differentiable coefficients as well.

The definite-parity argument also applies to a real even polynomial denominator \(Z\) that has no real zeros, is irreducible over \(\mathbb C\), and has a compact smooth component \(S\) of \(Z(ix)=0\) with nonzero gradient and strictly positive Gaussian curvature. Put \(h=|\nabla_x Z(ix)|\), where the gradient is taken of the real function \(x\mapsto Z(ix)\). The tangent projection, weighted divergence, and focusing proof on \(S\) give the same contradiction, with the positive order-two term \(6h^2\) after the odd-parity change of coordinates. If a polynomial numerator vanishes on \(S\), use the holomorphic implicit-function chart at any point of that component. The restriction is holomorphic in two local coordinates and vanishes on an open real rectangle, so it vanishes in the whole complex chart by separate application of the one-variable identity theorem. On the irreducible hypersurface this forces polynomial divisibility by \(Z\). The argument excludes all poles in a spatially decaying rational profile of that definite parity and denominator.

There is also a parity-free exclusion on such a component when the complex leading tangent field \(a(x)=A(ix)\) is bilinearly null. A covariant derivative of a nonzero null tangent field on a complexified surface is proportional to that field, since its orthogonal tangent line is its own span. Taking the trace gives \(\nabla_a a=(\operatorname{div}_S a)a\). Let the pole order be \(p\ge2\). The ambient divergence is \(\operatorname{div}_S a-a(\log h)\), so the highest tangential equation on \(S\) implies

\[
 \operatorname{div}_S(h^{-p}a)=6(p-1)i\,h^{2-p}\mathbf 1_{p=2}
\]

where \(a\ne0\). If \(a\) is not identically zero, that open set is dense by analyticity and the equation holds everywhere by continuity. For \(p=2\) the right side has nonzero integral on the compact surface. For \(p>2\), the quarter-turn \(J\) multiplies a nonzero null vector by \(i\) or \(-i\), locally with constant sign. Both \(h^{-p}a\) and its quarter-turn are then divergence-free, including at zeros by continuity. The associated complex one-form is closed and co-closed. The real compact component has genus zero by positive curvature, so the one-form vanishes. In either case the leading numerator vanishes on \(S\) and is divisible by \(Z\).

## Finite sums of real powers

The obstruction also applies to \(U=\sum_j Z^{-p_j}A_j(y,s)\) with finitely many real exponents, polynomial numerators, and the same fixed spatial parity. Combine exponents differing by integers by using the largest one as the exponent of that class. The classes modulo integers have distinct monodromy factors \(e^{-2\pi i p_j}\) around the imaginary quadric. After analytic continuation to a punctured neighborhood of that quadric, successive turns give an invertible Vandermonde system. The divergence identity therefore holds class by class. The same argument applied to \(U(-y,s)\mp U(y,s)\) gives the fixed parity of each class. In particular, the leading vector in every class of positive pole order is tangent to the quadric.

Let \(p>0\) be the largest remaining exponent. Its leading class has the same tangent extension and analytic remainder as before, so the convection from that class alone has its highest possible exponent \(2p\). The exponent from a cross interaction of two positive classes is at most the sum of their orders. The possible extra derivative of \(Z\) cancels at leading order by tangency of the advecting class. Cross interactions involving an order \(p_j\le0\) have exponent at most \(p+1\). Terms from a lower class therefore cannot contribute to the highest tangential equation at \(q=\max(p+2,2p)\). The curl of the pressure-gradient representative at order \(q+1\) again forces its coefficient at order \(q\) to be normal. This conclusion uses only \(q>0\), since the derivative of the real-power term with exponent \(-q\) has a nonzero coefficient \(-q\). For \(0<p<2\) the sole tangential term is viscous and the leading vector vanishes, with no parity assumption needed for this step. For \(p\ge2\) the same focusing argument applies, and \((j/h)^p\) is positive before the first focal time for any real \(p\ge2\).

After dividing its leading polynomial by \(Z\), the class has order \(p-1\). Repeat until every order is nonpositive. On a ray the largest-degree nonzero polynomial in a class then grows or stays of constant size after multiplication by its nonnegative power of \(Z\). All top polynomial degrees have the same parity. Distinct classes have distinct leading radial powers on a generic ray, because equality would force their exponents to differ by an integer. Hence the total can decay on every ray only if every polynomial is zero.

## Several separated quadratic poles

For integer powers the same exclusion holds for a polynomial numerator divided by \(\prod_j(1+y^{\mathsf T}D_j y)^{p_j}\), provided the imaginary real ellipsoids \(\{x^{\mathsf T}D_j x=1\}\) are pairwise disjoint. Near any one compact imaginary ellipsoid the other factors are analytic and nonzero. Absorb them into the analytic leading numerator for the local pole calculation. Its restriction to the imaginary ellipsoid is still real or pure imaginary with the chosen parity, because all absorbed factors have real nonzero values there. The previous focusing argument makes it vanish everywhere on the ellipsoid, so the original polynomial numerator is divisible by that quadratic factor. Repeat for every pole. In particular, introducing several concentric quadratic length scales with distinct radii cannot give an exact decaying rational similarity profile of definite parity.

## Removing the parity hypothesis for spherical poles

For the spherical denominator \(1+y\cdot y\), the exclusion of every positive pole order in a finite sum of real powers holds for arbitrary spatial parity. Continue the leading field to the full complex unit quadric \(\mathcal Q=\{x\in\mathbb C^3:x\cdot x=1\}\) by putting \(a(x)=A(ix)\). The leading field and its intrinsic divergence on \(\mathcal Q\) are restrictions of polynomials. Indeed \(a\) is the restriction of the polynomial numerator evaluated at \(ix\), and the tangent projection and its derivatives have constant nonzero denominator on the quadric. Use the complex bilinear metric and the associated tangent covariant derivative. The argument for \(0<p<2\) is independent of parity. For \(p\ge2\), equation (1) becomes

\[
\nabla_a a-\frac{p}{p-1}(\operatorname{div}a)a+iC_p a=0,
\qquad C_p=24\mathbf 1_{p=2}.
\tag{3}
\]

Each spatial derivative acquires the factor \(-i\) in the change from \(y\) to \(x\), which gives the sign of the last term.

First suppose \(a\cdot a\equiv0\). Wherever \(a\ne0\) its tangent orthogonal complement is its own span, so every \(\nabla_X a\) is a multiple of \(a\). The trace of the resulting rank-one derivative gives \(\nabla_a a=(\operatorname{div}a)a\). A nonzero analytic field would therefore satisfy \(\operatorname{div}a=(p-1)i C_p\) identically, by (3). For \(p=2\), integrating this constant divergence on the real unit sphere is impossible. For \(p>2\), the null tangent field on the real sphere lies locally in a complex eigenline of the tangent quarter-turn \(J\), with \(Ja=\pm i a\). Its divergence and the divergence of \(Ja\) both vanish, first on the nonzero set and then everywhere by continuity. Its two real one-forms are consequently closed and co-closed and vanish on the sphere. Thus \(a\) vanishes on the real sphere, which by polynomial divisibility makes it zero on \(\mathcal Q\).

In the other case, work on a connected open patch where a square root \(f\) of \(a\cdot a\) is nonzero, and write \(v=a/f\), \(\kappa=\operatorname{div}v\). Put \(S_p=(p-1)iC_p\). The two components of (3) give \(\nabla_v v=0\) and

\[
v(f)+p\kappa f=S_p.
\tag{4}
\]

Start a geodesic at \((x_0,v_0)\) in this patch. The curve \(x(t)=x_0\cos t+v_0\sin t\) is entire in complex \(t\), and the holomorphic field agrees with its tangent near the initial time. The curvature equation gives \(\kappa(t)=j'(t)/j(t)\) there, with \(j(t)=\cos t+\kappa(0)\sin t\). The speed along the curve is the restriction near zero of the entire function \(F(t)=a(x(t))\cdot x'(t)\), since \(a\) is polynomial on the quadric. Consequently

\[
j F'+p j' F=S_p j
\tag{5}
\]

holds for all complex times by analytic continuation.

If \(\kappa(0)\ne\pm i\), the function \(j\) has simple complex zeros. For \(p>2\), the lowest coefficient of (5) at such a zero has the nonzero factor \(k+p\), where \(k\ge0\) is the vanishing order of \(F\) there. This contradicts (5), since \(F(0)\ne0\) and \(S_p=0\). For \(p=2\), (5) gives \((j^2F)'=S_p j^2\). Between any zero \(t_*\) and the next zero \(t_*+\pi\), the integral of \(j^2\) is \(\pi(1+\kappa(0)^2)/2\), while the change in \(j^2F\) is zero. This again contradicts (5). Thus \(\kappa\) must be a constant \(\epsilon i\) on the connected patch, where \(\epsilon=\pm1\).

It remains to treat these two constant values. Let \(w=x\times v\), so that \(v,w\) form an orthonormal tangent frame in the bilinear metric. The ambient derivative of \(x+\epsilon i v\) in the direction \(w\) is \((1+\epsilon i\kappa)w=0\). Its derivative in the direction \(v\) is \(-\epsilon i(x+\epsilon i v)\). Therefore its projective direction is constant on the patch, represented by a nonzero null vector \(N\). Since \(x\cdot(x+\epsilon i v)=1\), writing \(d=N\cdot x\) gives

\[
v=-\epsilon i\left(\frac{N}{d}-x\right).
\]

Choose a unit vector \(B\) orthogonal to \(N\), and a null vector \(M\) with \(N\cdot M=1\) and \(B\cdot M=0\). In the coordinates \(d=N\cdot x\), \(b=B\cdot x\), \(e=M\cdot x\), the quadric equation is \(2de+b^2=1\). On \(d\ne0\) the vector field satisfies \(v(d)=\epsilon i d\) and \(v(b)=\epsilon i b\).

By (4), \(\operatorname{div}a=S_p-(p-1)\kappa f\). Since \(\kappa\) is a nonzero constant on the patch, \(f\) there is the restriction of a polynomial on the quadric. Set \(g=f-S_p/(p\kappa)\). The equation for \(g\) in the coordinates \((d,b)\) is \((d\partial_d+b\partial_b)g=-p g\). A polynomial on the quadric has, after reducing powers of \(de\), an expression on \(d\ne0\) of the form

\[
g=\sum_{j\ge0}d^j c_j(b)+\sum_{j\ge1}d^{-j}(1-b^2)^j q_j(b),
\]

with both sums finite and polynomial coefficients. The equation of negative degree \(-p\) eliminates every term of the first sum. In the second sum it requires the coefficient of \(d^{-j}\) to be a scalar multiple of a single monomial of degree \(j-p\), or zero if that degree is unavailable. Divisibility by \((1-b^2)^j\) makes every such coefficient zero. Hence \(f\) is constant on the patch. If \(p>2\), that constant is zero. If \(p=2\), it is nonzero and the polynomial identity \(d a=-\epsilon i f(N-dx)\) extends to the quadric, which is impossible at \(x=B\) where \(d=0\). The non-null case is therefore excluded.

The leading polynomial must vanish and the denominator can be removed repeatedly as before. If a finite sum of real powers ends with only nonpositive orders, leading radial growth exponents can coincide between two classes only with opposite polynomial parities. Such coefficients cannot cancel on all rays, by evaluating at both antipodal directions. Thus spatial decay again forces the entire profile to vanish. The same spherical argument applies at each of several distinct concentric rational denominators, since the other factors restrict to nonzero constants on that complex quadric and the leading field remains polynomial there.

### Vanishing branch terms and several concentric scales

Suppose a finite sum of products of real powers of distinct concentric denominators \(Z_j=a_j+y\cdot y\), with \(a_j>0\), remains after the positive pole orders have been removed. At each individual quadric the other denominators are nonzero constants on the surface, and their local analytic expansions depend only on \(Z_j\). Thus the leading vectors at that quadric are polynomial restrictions, and the positive-order argument applies there with a rescaled sphere. The order-two viscous coefficient on the rescaled quadric is still a nonzero constant. An analytic background from the other denominators contributes only lower orders to convection.

Even a vanishing branch term is impossible. At a given quadric, take the largest order \(p\) among nonzero noninteger classes, after combining any leading coefficients that cancel. This order is negative after removal of the positive orders. Incompressibility makes its leading vector tangent, since its normal derivative has the nonzero coefficient \(-p\) and is isolated in its noninteger class. The same class of the pressure gradient is curl-free by monodromy. In the momentum equation the largest remaining noninteger order is \(p+2\) from viscosity. A convection term with one analytic factor is at most of order \(p+1\), and with two noninteger factors it is at most \(2p+1<p+1\). The drift and time derivative are also at most of order \(p+1\). The top pressure coefficient is normal, since \(p+2\ne0\) and the curl at the next order again detects its tangent part. The tangential viscous coefficient is nonzero, since \(p(p+1)\ne0\) and the complex normal is noncharacteristic. Therefore this leading vector also vanishes, a contradiction to the choice of a nonzero noninteger class.

This removes every finite radial branch point. Decompose each polynomial numerator into homogeneous harmonics times powers of \(z=y\cdot y\). The coefficient of each retained harmonic is then a finite sum of real-power products in \(z\) times polynomials. Its only possible finite singularities lie at \(-a_j\), and these are removable by the local argument. The scalar coefficient is thus single-valued and entire in \(z\). It grows at most polynomially at complex infinity, because each real power of \(z+a_j\) has modulus \(|z+a_j|\) to that power on every branch. Cauchy's integral estimate makes each coefficient a polynomial. Spatial decay forces the resulting polynomial velocity to vanish. This gives the parity-free exclusion also for finitely many concentric real-power length scales.

## Leading equations with a finite logarithmic phase

For one quadratic denominator, suppose the trial includes factors \(e^{in\omega(s-\log Z)}\) for a finite set of integers \(n\), with \(\omega>0\), real parts of the exponents fixed, and polynomial numerators. For the largest real pole order \(p>0\), write the leading class as \(Z^{-p}A(y,\vartheta,s)+Z^{-p+1}B(y,\vartheta,s)\), where \(\vartheta=s-\log Z\) and \(A,B\) are finite Fourier polynomials in \(\vartheta\). Distinct real exponents modulo integers and distinct frequencies can again be separated in the divergence identity by their monodromy factors. The leading coefficient at any real pole order can also be tested at every real value of \(\vartheta\) by approaching the imaginary ellipsoid with \(Z>0\) tending to zero along sequences of the chosen phase.

In the same local calculation a normal derivative of \(Z^{-p}A\) has leading coefficient \(-(p+\partial_\vartheta)A\). It follows from incompressibility that the leading \(A\) is tangent to the imaginary ellipsoid at every phase, because \(p+\partial_\vartheta\) is invertible on periodic functions. Use the tangent extension as before. At the next order, abbreviate \(b=dZ(B)\) and obtain \((p-1+\partial_\vartheta)b=\operatorname{div}A\). The highest possible tangential convection and viscous terms are

\[
\begin{aligned}
&\nabla_A^\Sigma A-b(p+\partial_\vartheta)A &&\text{at order }2p,\\
&h^2(p+\partial_\vartheta)(p+1+\partial_\vartheta)A &&\text{at order }p+2.
\end{aligned}
\]

The tangential pressure coefficient vanishes by the curl equation and the invertibility of \(q+\partial_\vartheta\) at the highest real order \(q=\max(2p,p+2)>0\). Thus any leading real pole order strictly between zero and two is incompatible with the equation, even with the logarithmic phase. At order two, under even parity and the usual reality of the Fourier polynomial at real \((y,\vartheta)\), \(A(ix,\vartheta,s)\) is real. Its tangential convection is pure imaginary and its viscous term is real, so the viscous factor forces \(A=0\) at each phase in this case as well.

For odd parity at \(p=2\), the leading equation also has an energy test. Let \(d\mu=h^{-1}dS\,d\vartheta\), and put \(a=-iA(ix,\vartheta)\). Its weighted spatial divergence is \((1+\partial_\vartheta)b\). Pair the full leading tangent equation with \(a\) in \(d\mu\) and integrate over a phase period. The tangential transport contributes \(-\tfrac12\int (b+\partial_\vartheta b)|a|^2\), and \(-b(2+\partial_\vartheta)a\) contributes \(-2\int b|a|^2+\tfrac12\int (\partial_\vartheta b)|a|^2\). The phase derivative of first order in the viscous factor integrates to zero. Thus

\[
\int h^2(6|a|^2-|\partial_\vartheta a|^2)\,d\mu=\frac52\int b|a|^2\,d\mu.
\]

For example, if the retained phase frequencies have absolute value at most \(N\omega<\sqrt6\), a nonzero leading field requires \(\sup b\ge \tfrac25(\min h)^2(6-N^2\omega^2)\), by the Fourier derivative estimate on each phase circle.

For odd parity and \(p>2\), the real tangent field \(a(x,\vartheta)=-iA(ix,\vartheta)\) and the real scalar \(b\) obey the two leading equations

\[
(p-1+\partial_\vartheta)b=\operatorname{div}_S a-a(\log h),\qquad
\nabla_a^S a-b\partial_\vartheta a=pba.
\]

In the second equation the tangent direction is differentiated along a trajectory in \(S\times S^1\) with phase velocity \(-b\). On \(f=|a|>0\), define \(v=a/f\), \(c=-b/f\), and the unit projected characteristic \(Y=(v,c)\). It obeys \(Yf=-pcf\) and \(\nabla_Y v=0\) in the tangent bundle pulled back from \(S\). In particular its projection is a unit-speed geodesic with changing phase. Let \(w\) be the oriented unit tangent orthogonal to \(v\), put \(W=(w,0)\), and set \(\kappa=\langle\nabla_w v,w\rangle\), \(\zeta=\langle\partial_\vartheta v,w\rangle\). Then \(\nabla_Yw=0\), and \([Y,W]=-\kappa W-(Wc)\partial_\vartheta\). The curvature identity in the pulled-back bundle gives

\[
Y\kappa=-K-\kappa^2-(Wc)\zeta.
\]

This gives a conditional exclusion at real pole order \(p>2\). If \(c\) is bounded on the nonzero set and \(K+(Wc)\zeta\) is bounded below there by a positive number, the speed equation prevents extinction on any finite characteristic segment. Compactness and smoothness then give forward existence of the characteristic to every finite time. The Riccati equation instead forces \(\kappa\) to diverge in finite time, by the arctangent comparison above. Thus a nonzero leading field with bounded phase speed requires enough phase dependence to violate this positive lower bound. In particular a bounded phase speed depending only on the phase gives no such field, since \(Wc=0\). This test also applies to the ellipsoidal equation with phases. [Profile certificate](WeightedVelocityCertificate.md)

## Finite complex powers at concentric spherical denominators

The complex geodesic argument yields an unconditional exclusion for the finite logarithmic family with spherical denominators. More generally, suppose the velocity is a finite sum of polynomial numerators times products of fixed complex powers of \(a_j+y\cdot y\), with distinct positive \(a_j\). The coefficients may depend differentiably on similarity time. If the exact profile decays in space, then it vanishes. In particular this covers the finite radial logarithmic factors \((1+y\cdot y)^{-in\omega}\), with temporal factors included in the polynomial coefficients.

The homogeneous part of (3) excludes any polynomial tangent field on the complex unit quadric satisfying

\[
\nabla_a a-\frac{P}{P-1}(\operatorname{div}a)a=0\qquad(\operatorname{Re}P>1).
\tag{6}
\]

The null-field proof is unchanged, since \(1-P/(P-1)\ne0\). For a non-null field the speed equation is \(v(f)+P\kappa f=0\). At a simple zero of the complex Jacobi factor, the coefficient in (5) is \(k+P\ne0\). In the exceptional cases \(\kappa=\pm i\), the same projective null direction gives the same polynomial Euler equation, now of degree \(-P\). A Laurent coefficient could only be a monomial of a nonnegative integer degree \(j-P\), and the same divisibility argument makes it zero. Thus the homogeneous obstruction holds for complex \(P\) as stated.

At one selected sphere, group the fixed complex orders modulo integer differences, which leaves distinct monodromy factors. Choose leading orders over the full time interval, discarding a normal Taylor coefficient only when it vanishes identically in time on the quadric. Time differentiation therefore has the indicated order bound even at times when a leading vector vanishes. Let \(p>0\) be the largest real part of any such leading order. For \(p<2\) the earlier viscous argument applies to each top order \(P=p+i\eta\) separately. For \(p\ge2\), if a top vector has nonzero imaginary frequency, pick an exposed one \(\eta\ne0\) of largest absolute value and write \(P=p+i\eta\). The normal coefficient one order below each top vector is obtained by dividing its divergence by its own order minus one. An absent top vector has zero such normal coefficient, even when there is a tangential term of the corresponding frequency at the lower order. This follows from the separated divergence identity, since the divisor has real part \(p-1>0\).

At the complex order \(2P\), the tangential convection coefficient therefore comes solely from the exposed vector paired with itself and its normal correction. Lower real orders lose the leading normal derivative by tangency, and other top frequencies cannot sum to \(2\eta\). Viscosity has lower real order if \(p>2\). If \(p=2\), viscosity has no coefficient with imaginary frequency \(2\eta\) at this real order, since the corresponding top velocity term is absent. The pressure coefficient must be normal by the curl equation, as \(2P\ne0\). After the spherical change of coordinates the resulting equation is exactly (6). This contradicts the nonzero exposed vector. If the only top frequency is zero, the earlier parity-free real-order proof applies, including the viscous term at \(p=2\). Thus no positive real pole order remains.

For the residual nonanalytic classes at that sphere, choose the largest real part \(p\le0\) of a genuine order \(P\) outside the integer class. Its highest nonanalytic momentum coefficient is viscous at \(P+2\), as both the drift and all nonanalytic convection terms have real order at most \(p+1\). Incompressibility makes the leading vector tangent because \(P\ne0\), and the curl makes the matching pressure coefficient normal because \(P+2\ne0\). The nonzero factor \(P(P+1)\) rules out this leading vector as well. Each finite branch point is removable. The radial harmonic coefficient argument gives entire functions of \(y\cdot y\). For the polynomial growth estimate at infinity one can now take principal arguments on the cut plane, on which the absolute values of the complex powers are bounded by their real powers times constants depending only on the exponents. Continuity of the entire coefficients gives the same bound on the cut. The coefficients are polynomials by Cauchy's estimate, and physical decay forces zero.

The current order-seven and digitized order-nineteen checkpoints, including the half-step mean correction, belong to this family. Their Laurent monomials have nonnegative Cartesian polynomial powers after combining \(U_r\pm iU_\phi\) with the corresponding azimuthal orders \(m\pm1\). They serve as approximate centers for a correction in a larger space. Furthermore, on any compact parameter set in a fixed class of such trials where the differential momentum defect is continuous in space-time \(L^2\) and the velocity remains nonzero, the Leray-projected defect has a strictly positive minimum. A zero minimum would give a smooth curl-free momentum defect and hence a pressure for an exact decaying profile in the excluded class. This compactness statement gives no numerical lower bound without further estimates. [Numerical trials](CounterrotatingProfile.md) · [Full-space correction test](WeightedVelocityCertificate.md)

### Rational profiles with several real centers

Let the velocity be a rational function with polynomial numerator and a fixed denominator that is a product of integer powers of \((y-c_j)\cdot(y-c_j)+R_j^2\), where \(c_j\in\mathbb R^3\) and \(R_j>0\). The polynomial coefficients may depend differentiably on similarity time. Spatial decay forces such an exact profile to vanish for arbitrary parity and any finite collection of centers and radii.

Select a sphere of smallest radius \(R\) among the remaining genuine pole surfaces, with center \(c\). Use \(y=c+iR x\) on its pole, so \(x\cdot x=1\). A concentric factor of different radius restricts to a nonzero constant. Every factor with \(v=c-c_j\ne0\) restricts, up to a nonzero constant multiplier, to \(v\cdot x-\beta\), where

\[
\beta=\frac{i}{2R}\bigl(|v|^2+R_j^2-R^2\bigr)\in i\mathbb R\setminus\{0\}.
\]

The corresponding zero set on \(\mathcal Q\) is a smooth irreducible planar conic, since \(\beta^2\ne v\cdot v\). None of these conics meets the real unit sphere. Let \(p\) be the largest genuine pole order on this surface over the similarity-time interval. Its leading tangent field \(a\) at a time of nonvanishing is rational, with all poles on the indicated planar conics. The local divergence, curl and leading momentum calculations apply off the intersecting divisors. For \(p=1\) they force it to vanish. For \(p\ge2\) they give

\[
\nabla_a a-\frac{p}{p-1}(\operatorname{div}a)a+C a=0,
\qquad C=24 i R^3\mathbf 1_{p=2}.
\tag{7}
\]

If \(a\cdot a\equiv0\), the constant-divergence or Hodge argument for (3) applies directly on the real sphere, where \(a\) is smooth. Vanishing there implies \(a=0\) as a rational field.

In the non-null case, the projective direction of the normal \(x\times a(x)\) defines a rational map from \(\mathcal Q\) to the dual projective plane. On a patch where \(a\cdot a\ne0\), (7) says that the unparameterized integral curves of \(a\) are great circles. Thus the map is constant on an open arc of the plane section through a generic \(x\) with normal \(x\times a(x)\). This normal is non-null, so the section is an irreducible complex conic and the map is constant on its domain along the whole conic. In particular, the map takes the same value at \(x\) and \(-x\) generically. It descends to a rational map on \(\mathbb P^2\) via \(x\mapsto[x]\). In the projective chart \([t_1:t_2:1]\) the function field of the quadric is obtained by adjoining \(x_3\) satisfying \(x_3^2=(1+t_1^2+t_2^2)^{-1}\). Its even subfield is precisely the rational function field of that chart.

Every generic projective point lies on its image line, and the map is constant where defined along each generic image line. The base locus of this rational map consists of finitely many points, as is seen by removing the common factor of the three homogeneous polynomials representing it. Any two distinct generic image lines can intersect only in that base locus. Fix one such line. The closure of the family of image lines is irreducible and lies in the union of the pencils through its finitely many intersections with the base locus. The family therefore lies in a single pencil. For a nonzero representative \(N\) of its common point, the field is consequently \(a=gW\) with a rational scalar \(g\) and \(W=N-(N\cdot x)x\).

Put \(u=N\cdot x\). On the quadric, \(\nabla_W W=-uW\) and \(\operatorname{div} W=-2u\). Substitution in (7) gives the scalar equation \(Wg-(p+1)ug=(p-1)C\). The zeros of the vector \(W\) are at most two points, so a polar divisor of \(g\) would be one of the conics \(D=\{v\cdot x=\beta\}\cap\mathcal Q\) above. If \(g\) has pole order \(k>0\) at a generic point of \(D\) and \(W(v\cdot x-\beta)\) does not vanish on \(D\), the term \(Wg\) has unmatched order \(k+1\). Tangency would instead require \(v\cdot N-\beta N\cdot x=0\) for every \(x\in D\). Since \(\beta\ne0\) and \(D\) spans its affine plane, this forces \(N=\alpha v\) with \(\alpha(v\cdot v-\beta^2)=0\), a contradiction.

Thus \(g\) has no divisorial pole. On the smooth affine quadric it is regular and hence represented by a polynomial, so \(a=gW\) is a polynomial tangent field. Apply the parity-free polynomial exclusion in (3), which uses only that its scalar coefficient is nonzero when \(p=2\). This eliminates the supposed leading field. Repeat until the smallest sphere is removed and then choose the next smallest sphere. Division by each fixed irreducible factor preserves the differentiable coefficients. The remaining velocity is polynomial and spatial decay gives zero. [Normal-domain intersection used to remove possible isolated poles](https://stacks.math.columbia.edu/tag/031T)

### Algebraic radial coefficients

The same argument excludes a fixed finite dictionary of algebraic radial functions. More precisely, let each component of the velocity be a finite sum of homogeneous harmonic polynomials \(H_l(y)\) multiplied by fixed algebraic functions of \(z=y\cdot y\), with differentiable coefficients in time. Suppose the velocity is smooth on real space and decays there. Every branch of the fixed dictionary has finitely many candidate singularities, and near them its convergent Puiseux expansion has finitely many negative powers and finitely many classes modulo integer differences. [Flajolet and Sedgewick, Newton–Puiseux theorem](https://algo.inria.fr/flajolet/Publications/ch4567.pdf#page=199)

At a nonzero singularity \(z_0\), the pole surface is \(y\cdot y=z_0\) and the change of variables \(y=\sqrt{z_0},x\) identifies it with the complex unit quadric. The leading coefficients are still polynomial restrictions, since the radial Taylor and Puiseux coefficients are scalars. The real-power proof on the complex sphere applies. Its constant coefficient at order two changes by a nonzero scalar because \(\nabla(y\cdot y-z_0)\cdot\nabla(y\cdot y-z_0)=4z_0\). The order-two complex argument uses only that the resulting constant is nonzero. The vanishing-branch argument then removes every noninteger class at \(z_0\).

At \(z=0\), project a smooth velocity slice onto a spherical harmonic of degree \(l\). On real radii its Taylor expansion to arbitrary order has only powers \(r^{l+2j}\), by decomposing the homogeneous terms of the spatial Taylor polynomial into spherical harmonics. Dividing by \(r^l\) gives the projected radial scalar an asymptotic Taylor expansion to arbitrary order in \(z=r^2\). A convergent Puiseux expansion with a pole or noninteger power cannot have this property. The radial coefficients therefore extend analytically through zero as well. The resulting entire algebraic coefficients have polynomial growth by the Puiseux expansion at infinity and hence are polynomials. This reduces the velocity to a polynomial, which vanishes by the assumed decay.

## Arbitrary squarefree polynomial denominators

Suppose a spatially analytic solution of the unforced similarity equations on a time interval is rational in \(y\in\mathbb R^3\). Let its components have a common fixed squarefree polynomial denominator \(D(y)\) and polynomials in the numerator with differentiable time coefficients. If the velocity decays at infinity on each slice, it vanishes. The denominator can have arbitrary degree and complex irreducible factors. The only possible complication in the simple-pole computation is a factor whose entire regular locus is characteristic for the complex Laplacian. Such a factor always has a real point, as follows.

### A characteristic algebraic surface meets real space

Let \(X\) be an irreducible complex algebraic surface in \(\mathbb C^3\). Assume that the projective normal \([\nu]\) of its tangent plane at each smooth point is null, meaning \(\nu\cdot\nu=0\) for the complex bilinear form. If the projective normal is constant, the regular locus is tangent to one fixed plane. The linear function \(\nu\cdot y\) is then constant on \(X\), by irreducibility in characteristic zero. The map \(x\mapsto\nu\cdot x\) from \(\mathbb R^3\) to \(\mathbb C\) is onto because the real and imaginary parts of a nonzero null vector are nonzero, orthogonal and have equal length. Thus this affine plane meets \(\mathbb R^3\).

Otherwise take an affine parameter \(\zeta\) on the normal conic and write

\[
 v(\zeta)=(1-\zeta^2,i(1+\zeta^2),2\zeta),\qquad B=y\cdot v(\zeta).
\]

On the regular locus in this chart, \(dB=(y\cdot v'(\zeta))d\zeta\), since \(v\cdot dy=0\). The rational functions \((\zeta,B)\) therefore have a one-dimensional irreducible image closure, by the characteristic-zero rank criterion. Take the smooth compact complex curve \(\mathcal C\) normalizing its projective closure. Remove finitely many points so that \(\zeta,B\) are finite, \(\zeta\) is a local coordinate, the plane image is smooth, and each remaining value is attained at some regular point of \(X\) with \(d\zeta\ne0\). The last deletion is finite because the image of that dense open locus is constructible and dense in a curve. The remaining surface \(\mathcal C^\circ\) is connected. [Constructibility of the image](https://stacks.math.columbia.edu/tag/054K) · [Nonsingular projective curve models](https://stacks.math.columbia.edu/tag/0BXX)

At any parameter in \(\mathcal C^\circ\), the corresponding points of \(X\) satisfy \(y\cdot v=B\) and \(y\cdot v'=dB/d\zeta\). These two independent equations cut out an affine complex line in direction \(v\), since \(v\cdot v=v\cdot v'=0\). At an attained point with \(d\zeta\ne0\) the local fiber has complex dimension one, so the whole affine line lies in \(X\) by polynomial continuation along the line.

Its direction spans the real plane of the real and imaginary parts of \(v\). A unit real vector perpendicular to both is

\[
 n=\frac{\bar\zeta\,v-(1+|\zeta|^2)v'/2}{1+|\zeta|^2}
  =\frac{(\zeta+\bar\zeta,i(\bar\zeta-\zeta),|\zeta|^2-1)}{1+|\zeta|^2}.
\]

Varying a complex multiple of \(v\) removes any component of \(\operatorname{Im}y\) in that real plane. Hence the line meets \(\mathbb R^3\) exactly when its signed distance

\[
 h=\operatorname{Im}\left(\frac{\bar\zeta B}{1+|\zeta|^2}-\frac12\frac{dB}{d\zeta}\right)
\]

is zero. Put \(F=\bar\zeta B/(1+|\zeta|^2)-B'/2\). Holomorphy of \(B\) in the local coordinate gives \(\partial_{\bar\zeta}F=B/(1+|\zeta|^2)^2\) and

\[
 (1+|\zeta|^2)^2\partial_\zeta\partial_{\bar\zeta}F=-2F.
\]

If all these lines miss \(\mathbb R^3\), then \(h\) has a fixed nonzero sign on \(\mathcal C^\circ\). In any holomorphic coordinate \(w\), the ordinary Laplacian of \(|h|\) equals \(-8|\zeta'(w)|^2|h|/(1+|\zeta|^2)^2\). Thus \(e^{-|h|}\) is strictly subharmonic. It is bounded above by one, so it extends subharmonically across each of the finitely many punctures. A subharmonic function on the compact connected curve is constant by the maximum principle, a contradiction. Some line meets real space.

### Applying the geometry to the momentum equation

For an irreducible factor \(Z\) of \(D\), assume first that \(Z=0\) is characteristic everywhere on its regular locus. Its real point has a complex neighborhood where the analyticity of the velocity on that slice gives a holomorphic extension. Multiplication by the common denominator and analytic continuation identify the extended numerator with \(D U\) there. The numerator then vanishes on an open subset of the regular locus of \(Z=0\), since every neighborhood of a point of this irreducible surface meets its regular locus. Each numerator is therefore divisible by \(Z\). This holds on every slice.

If the surface is noncharacteristic at a generic point, use a neighborhood where all other factors are nonzero. There \(U=A/Z+B_0\) with \(A,B_0\) analytic in space. On the surface, incompressibility gives \(\nabla Z\cdot A=0\). The coefficient at order \(Z^{-3}\) in convection vanishes for this reason, while viscosity contributes \(-2(\nabla Z\cdot\nabla Z)A\). Linear terms have order at most two. The rational pressure-gradient representative is curl-free, so its order-three coefficient is parallel to \(\nabla Z\), by taking the order-four curl. The viscous coefficient is tangent and the normal is nonnull, hence \(A=0\) on the surface. Again every numerator is divisible by \(Z\). Removing each factor leaves a polynomial velocity, which vanishes by decay. The argument also excludes any individual simple factor when the common denominator contains higher powers of other factors.

The denominator may also vary differentiably in time. At a slice where it is squarefree, the quotient rule gives at most a double pole in \(\partial_s U\) at every simple factor. The order-three argument therefore applies unchanged on that slice. If squarefree slices are dense in time, continuity gives zero throughout the interval.
