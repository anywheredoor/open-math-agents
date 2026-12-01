# A fixed Bessel-weighted prime formula for the second central derivative

For \(E_0=E_{57715}\) and its rank-zero companion \(E_1=E_{35}\), the double-gamma cutoff of the [finite prime-order test](bsd-quadratic-prime-order-test.md) admits a reflection at the exact central point. It expresses \(L''(E_0,1)\) as a single absolutely convergent weighted sum, without dividing by a small approximant. A related integral removes all the local corrections and higher prime powers. Each finite prime truncation of that integral vanishes identically, and the entire possible nonzero value is a signed contribution escaping to large scales.

## The reflected completed derivative

Use the full rational \(L\)-functions \(L_0,L_1\) in this note. Write \(c_j=\sqrt{N_j}/(2\pi)\), \(C=c_0c_1\), and \(b=\tfrac12\log(c_0/c_1)\). Let \(D=L_0L_1\) and \(B=-\tfrac12(L_0'/L_0-L_1'/L_1)\). If \(d_n,e_n\) denote the coefficients of \(D,DB\), respectively, then

\[
 e_n=\frac12\sum_{uv=n}a_{0,u}a_{1,v}\log(u/v).
\tag{1}
\]

Put \(\Lambda_j(s)=c_j^s\Gamma(s)L_j(s)\) and \(H(z)=\Lambda_0(1+z)\Lambda_1(1+z)/C\). Both root numbers are \(+1\), so \(H\) is even. The common gamma derivative cancels in the difference, giving

\[
 G(z)=H(z)(B(1+z)-b)
 =-\frac{\Lambda_0'(1+z)\Lambda_1(1+z)-\Lambda_0(1+z)\Lambda_1'(1+z)}{2C}.
\tag{2}
\]

The function \(G\) is entire and odd. The exact lower vanishings \(L_0(1)=L_0'(1)=0\) give \(H(z)=D''(1)z^2/2+O(z^3)\) and

\[
 (G/z)(0)=-D''(1)/2=-L_1(1)L_0''(1)/2.
\tag{3}
\]

These identities hold in either branch of the analytic order. [Exact lower vanishings](congruent-rank-four-57715.md#exact-central-value-and-the-remaining-derivative) · [Companion central value](congruent-kummer-lattices-57715.md#the-isogeny-comparison-for-the-strong-formula)

Let \(\Phi_1(y)=\Pr(UV\ge y)\) for two independent exponential variables of mean one, and set

\[
 Z(x)=\sum_{n\ge1}\frac{d_n}{n}\Phi_1\!\left(\frac{n}{Ce^x}\right),\qquad
 J(x)=\sum_{n\ge1}\frac{e_n-bd_n}{n}\Phi_1\!\left(\frac{n}{Ce^x}\right).
\]

In the convention \(e^{-zx}dx\) the bilateral transforms are \(H(z)/z\) and \(G(z)/z\), initially for \(\Re z>1/2\) by the Mellin identity for \(\Phi_1\). On inversion both contours can be moved across zero, since the two quotients are entire. The horizontal integrals vanish by gamma decay and polynomial growth of the two uncompleted modular \(L\)-functions and their fixed derivatives on strips. Changing \(z\) to \(-z\) in the inverse transforms, then moving the line back, gives

\[
 Z(-x)=-Z(x),\qquad J(-x)=J(x).
\tag{4}
\]

Both functions are rapidly decreasing at negative infinity by the probability cutoff and polynomial coefficient bounds. More precisely they are \(O_E(\exp(-c e^{|x|/2}))\) at both ends, using (4) for the positive end. Their bilateral integrals therefore continue to zero. In particular \(\int_{\mathbb R} Z(x)\,dx=0\) and \(\int_{\mathbb R}J(x)\,dx=-D''(1)/2\).

## One fixed weighted sum

The gamma cutoff at shape one is \(\Phi_1(y)=2\sqrt y\,K_1(2\sqrt y)\), from \(\int_0^\infty e^{-t-y/t}dt\). Its integral from \(y\) to infinity against \(dt/t\) is \(2K_0(2\sqrt y)\). Integrate the defining series for \(J\) on \(x\le0\) and use its evenness. Absolute interchange follows from the exponential decay of the integrated weights in \(\sqrt n\) and (1). The result is

\[
 \boxed{\displaystyle
    L_1(1)L_0''(1)=-8\sum_{n\ge1}\frac{e_n-bd_n}{n}K_0(2\sqrt{n/C}).}
\tag{5}
\]

The bound \(K_0(t)\le e^{-t}\sqrt{\pi/(2t)}\) follows from the integral \(\int_0^\infty e^{-t\cosh v}dv\) and \(\cosh v\ge1+v^2/2\). The coefficient bounds \(|a_{j,n}|\le2n\) and \(\tau(n)\le2\sqrt n\) give \(|e_n-bd_n|\ll_E n^2\), so the tail after \(n=M\) is \(O_E(M^{5/4}e^{-2\sqrt{M/C}})\) for large \(M\). Integrating the elementary upper bound after substituting \(t=\sqrt n\) justifies the power of \(M\). [Bessel integrals and derivative identities](https://dlmf.nist.gov/10.32) · [Derivative of \(K_0\)](https://dlmf.nist.gov/10.29.E3)

The conductors are \(32\cdot57715^2\) and \(32\cdot35^2\), hence \(b=(\log17+\log97)/2\). At primes outside \(S=\{2,5,7,17,97\}\) the logarithmic derivative \(B\) uses only odd powers of primes with \(\chi_{1649}(\ell)=-1\). At \(2,5,7\) both curves are additive, so those factors of \(B\) vanish. At \(17,97\), \(E_0\) is additive and \(E_1\) has good reduction; the coefficient at \(\ell^v\) of \(B\) is \(-\tfrac12t^{(1)}_{\ell,v}\log\ell\). Thus the two bad-prime corrections and the conductor correction in (5) use only \(\log17,\log97\), with the remaining logarithms supported in the selected sector.

## An integral using primes alone and the escaping contribution

Set \(\mathcal P_X(x)=\sum_{\ell\le X,\ \ell\notin S,\ \chi_{1649}(\ell)=-1}(a_{0,\ell}\log\ell/\ell)Z(x-\log\ell)\), and let \(\mathcal P(x)\) be the locally uniform limit as \(X\to\infty\). Local uniform convergence follows from the decay of \(Z\) at negative infinity and the Hasse bound. For each finite \(X\), translation invariance and (4) give

\[
 \int_{\mathbb R}\mathcal P_X(x)\,dx=0.
\tag{6}
\]

The complete prime-power expansion in absolute convergence at each fixed \(x\) is \(J(x)+bZ(x)\). The part from the bad primes and from powers \(v\ge3\) of the allowed primes converges absolutely in \(L^1(dx)\): the norm of a translated \(Z\) is unchanged, and the coefficient magnitudes sum to a finite value by the Hasse bound and the finite bad set. Its integral is zero by (6) for each shifted \(Z\). Prime squares are absent at all good primes by the quadratic projection. The term \(bZ\) has integral zero, so the pure-prime limit is integrable and

\[
 \boxed{\displaystyle\int_{\mathbb R}\mathcal P(x)\,dx=-\tfrac12 L_1(1)L_0''(1).}
\tag{7}
\]

In particular these integrals would commute with the limit in (6) if the prime truncations had uniformly small absolute tails. The negative tails already have that bound uniformly in \(X\), by the sum of \((\log\ell)/\sqrt\ell\) times \(O_E(\exp(-c\sqrt\ell\,e^{-x/2}))\) for sufficiently negative \(x\). Consequently for each fixed \(R\), local uniform convergence and (6) give

\[
 \lim_{R\to\infty}\lim_{X\to\infty}\int_R^\infty\mathcal P_X(x)\,dx
 =\tfrac12 L_1(1)L_0''(1).
\tag{8}
\]

An upper bound tending to zero for \(\sup_X\int_R^\infty|\mathcal P_X(x)|dx\) would force analytic rank four. Equations (6)–(8) identify why the exact cancellation at each finite prime cutoff does not prove this bound.

The escaping contribution has an explicit localized form. Put \(Q(y)=\int_{-\infty}^y Z(x)dx\). It is even by (4), rapidly decreasing at each end, and its bilateral transform is \(H(z)/z^2\). In particular \(\int Q(y)dy=D''(1)/2\). By integrating the finite sum and using \(\int Z=0\),

\[
 \int_R^\infty\mathcal P_X(x)dx
 =-\sum_{\substack{\ell\le X, \ell\notin S\\ \chi_{1649}(\ell)=-1}}
    \frac{a_{0,\ell}\log\ell}{\ell}\,Q(R-\log\ell).
\]

This expresses the needed signed estimate using only the selected prime class and a rapidly localized, even cofactor. The signed estimate remains open. The absolute-tail criterion preceding (8) can be ruled out, as follows. [Lean algebraic checks](../BSDReflectedPrimeBessel.lean)

## No fixed-width cutoff has uniformly small absolute tails

Let \(d\mu(u)=\sum_{\ell} (a_{0,\ell}\log\ell/\ell)\delta_{\log\ell}(du)\), using the primes selected in \(\mathcal P_X\). Write \(r=\operatorname{ord}_{s=1}L_0(s)\), so \(r\ge2\). For \(\Re z>1/2\) the Laplace transform \(M(z)=\int e^{-zu}d\mu(u)\) is absolutely convergent and is \(B(1+z)\) minus the bad factors and the higher prime powers. The latter terms are holomorphic on \(\Re z>-1/6\) by the same coefficient bounds. Therefore \(M\) continues meromorphically there and has residue \(-r/2\) at zero.

Take a bounded real function \(w\) of bounded variation with limits \(w(-\infty)=0\), \(w(\infty)=1\), and define a cutoff centered at \(t\) by

\[
 P_{t,w}(x)=\int w(t-u) Z(x-u)\,d\mu(u).
\]

The sharp cutoff is \(w=\mathbf1_{[0,\infty)}\). Let \(h\) be any bounded measurable real function of compact support, \(|h|\le1\). For \(g_h(t)=\int h(y)P_{t,w}(t+y)\,dy\), absolute convergence for \(\Re z>1/2\) gives

\[
 \int_{\mathbb R} e^{-zt}g_h(t)\,dt=M(z)K_h(z),\qquad
 K_h(z)=\int h(y)\int_{\mathbb R}e^{-zv}w(v)Z(y+v)\,dv\,dy.
\tag{9}
\]

Here \(K_h\) is entire, and \(g_h\) decays superexponentially as \(t\to-\infty\) by the negative tail of \(Z\) and the bound on the prime coefficients. If \(g_h\) is bounded for large positive \(t\), its bilateral transform is holomorphic for \(\Re z>0\) and coincides there with the meromorphic continuation in (9). In particular, the real Abel limit is

\[
 \lim_{z\downarrow0}z\int_{\mathbb R}e^{-zt}g_h(t)dt
  =-\tfrac r2\int h(y)F_w(y)dy,
 \qquad F_w(y)=\int_{\mathbb R}w(v)Z(y+v)dv.
\tag{10}
\]

For any bounded \(g_h\) on the positive half-line the absolute value of its Abel limit is at most \(\limsup_{t\to\infty}|g_h(t)|\), by splitting the integral at a large fixed \(t\). For a compact interval \(I\), use \(h=\mathbf1_I\operatorname{sign}(F_w)\). If the window mass below has finite limsup, this \(g_h\) is bounded and (10) applies. If it has infinite limsup, the same lower bound is immediate. In either case,

\[
 \limsup_{t\to\infty}\int_{t+I}|P_{t,w}(x)|dx
 \ \ge\ \tfrac r2\int_I|F_w(y)|dy.
\tag{11}
\]

Integration by parts gives \(F_w(y)=-\int Q(y+v)\,dw(v)\). Thus \(F_w\) is continuous and integrable. For the sharp cutoff \(F_w=-Q\), which is nonzero because \(H\) is nonzero. More generally the Fourier transform of the reflected finite measure \(dw\) is continuous and equals one at frequency zero, and the Fourier transform of \(Q\) is nonzero and entire. Their product cannot vanish identically. Therefore \(F_w\ne0\) for every fixed transition as above. Taking increasing intervals \(I\) in (11) shows that for every real \(R\),

\[
 \sup_t\int_R^\infty |P_{t,w}(x)|dx\ \ge\ \tfrac r2\|F_w\|_1\ >0.
\tag{12}
\]

This proof does not require a prime number theorem at the central line. In particular, the central zero alone rules out the proposed uniform absolute-tail estimate even in the rank-four branch of the test.

## Broadening the transition isolates the unknown derivative in the residue

Take a smooth nondecreasing transition \(w\) whose derivative has compact support and use \(w_T(v)=w(v/T)\). Put \(q_0=\int Q=D''(1)/2\). The first moment of \(Q\) is zero by evenness, so Taylor's formula with integral remainder yields

\[
 \left\|F_{w_T}+q_0 w_T'(-\cdot)\right\|_1
 \le \frac{\|w'''\|_1}{2T^2}\int_{\mathbb R} y^2|Q(y)|dy.
\tag{13}
\]

Indeed expand \(w_T'(x-y)\) about \(-y\) in \(F_{w_T}(y)=-\int Q(x)w_T'(x-y)dx\). The constant term gives \(-q_0w_T'(-y)\) and the linear term integrates to zero. Translation invariance bounds the remainder using \(\|w_T'''\|_1=T^{-2}\|w'''\|_1\). As \(\|w_T'\|_1=1\), the limiting norm of the zero-frequency residue in (10) is \(r|D''(1)|/4\). If the exact second derivative vanishes, this part of the residue is \(O(T^{-2})\) in \(L^1\). Equation (13) controls the central residue profile and leaves other frequencies and any exchange with the broadening limit unproved.

There is a signed smoothing for which the contribution from other frequencies can be controlled unconditionally. Let \(\nu\) be the measure of bad-prime and higher-power coefficients, so \((\mu+\nu)*Z=J+bZ\), where convolution uses the logarithmic prime coordinate. For \(0<\delta<1/6\), one has \(\int e^{\delta u}|d\nu(u)|<\infty\). Integrating from negative infinity and using the reflected decay of \(J,Q\) gives

\[
 V(t)=(\mu*Q)(t)=\int_{-\infty}^t J(x)dx+bQ(t)-(\nu*Q)(t)
 =-\tfrac12 D''(1)+O_{E,\delta}(e^{-\delta t}).
\tag{14}
\]

For the last term use \(e^{\delta t}|(\nu*Q)(t)|\le \sup_x e^{\delta x}|Q(x)|\int e^{\delta u}|d\nu(u)|\). The estimate also holds for negative \(t\) with an enlarged constant. Convolution in the cutoff center, holding \(y\) fixed, then yields

\[
 \int_{\mathbb R} Q(t-s)P_{s,w}(s+y)ds
 =-\tfrac12 D''(1)F_w(y)+O_{E,\delta,w,I}(e^{-\delta t}),\qquad y\in I,
\tag{15}
\]

for any fixed compact interval \(I\). To see this, write \(P_{s,w}(s+y)=(\mu*k_y)(s)\) with \(k_y(v)=w(v)Z(y+v)\). Absolute interchange follows from exponential decay in both directions of \(Q,k_y\) at every fixed rate and the absolute convergence of \(M\) for \(\Re z>1/2\). The result is \(V*k_y\), and the error in (14) is integrable against \(e^{\delta v}|k_y(v)|dv\), uniformly for \(y\in I\). The asymptotic holds in either rank branch and its limiting amplitude still depends on the central derivative.

Removing all four zeros in the certified central cluster from the multiplier instead gives a weight with positive central value in either branch. The derivative of its prime convolution distinguishes a collision from a real or imaginary split pair by a one-sided sign criterion. [Prime sum for the central cluster](bsd-near-central-prime-probe-57715.md)
