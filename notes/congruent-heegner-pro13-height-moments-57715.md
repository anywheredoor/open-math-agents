# Heegner height moments in the anticyclotomic 13-power tower

The height average over characters of the actual \(\mathbb Z_{13}\)-extension has the same split-prime limiting densities as the full ring-class average. The proof below gives a uniform Fourier estimate for test ideals of norm up to \(q^{1/7872}\) at conductor \(q=13^m\). At a prime whose ideal class generates the tower, it bounds the mass in an arc of length \(1/\log q\) about the trivial phase from below. Dividing the complex character components of the Heegner point by the cube of that group-ring difference increases the total real height by at least a constant times \((\log q)^5\). This gives a direct test of whether the earlier integral cubic divisibility can supply a bounded real height in the same family. [Full ring-class average](congruent-heegner-height-moments-57715.md) · [Integral cubic class](congruent-heegner-genus-tower-57715.md)

## Character projection and the ramified ideals

Retain \(F=\mathbb Q(\sqrt D)\), \(D=-2135455=-37\cdot57715\), \(p=13\), the unramified genus character \(\chi\), and the level-32 CM form \(f\). The class number is \(656\), prime to \(p\), and \(p\) splits. The ring class group \(G_Q\) at \(Q=p^j\), \(j\ge1\), has cyclic \(p\)-part of order \(p^{j-1}\) and a prime-to-\(p\) subgroup \(T_Q\) of order \(M=(p-1)656=7872\). This follows from the exact ring class sequence with kernel \((\mathcal O_F/Q)^{\times}/(\mathbb Z/Q)^{\times}\), since the field units are rational. Its \(p\)-parts give the anticyclotomic \(\mathbb Z_p\)-tower. [Maximal class group calculation](congruent-heegner-genus-trace-57715.md) · [Ring class number and quadratic forms](https://arxiv.org/pdf/1410.4915#page=14)

For \(m\ge2\) let \(H_q^{\mathrm{wild}}(\mathfrak a)=\mathbb E_\psi\,\overline{\psi(\mathfrak a)}\mathcal L'_\psi(1/2)\), averaging over characters of the cyclic \(p\)-part of exact order \(p^{m-1}\). Use the central derivative and smoothing \(V\), \(Y_q=32|D|q^2/(2\pi)^2\) and the diagonal Dirichlet series \(D_{\mathfrak a}(s)\) defined in the full ring-class calculation. Orthogonality changes its class indicator to
\[
\frac{p\,\mathbf1_{[\mathfrak b]_q\in[\mathfrak a]_q T_q}-\mathbf1_{[\mathfrak b]_{q/p}\in[\mathfrak a]_{q/p}T_{q/p}}}{p-1}.
\]
Here \(\mathfrak a\) is primitive, of norm \(A_0\), and prime to \(2pD\). The two cosets each consist of \(M\) classes. Their bounded-norm contributions come from the 32 fixed ideals \(\mathfrak a\mathfrak r_U\), where \(\mathfrak r_U\) is the product of the ramified primes indexed by a subset \(U\) of \(\{5,7,17,37,97\}\). Their classes are in the coset since their quotients from \(\mathfrak a\) square to rational ideals prime to \(p\). They are distinct at every \(Q\) under consideration. Indeed, a principal ideal relating two such products has a generator \(\alpha\) with \(\alpha^2\in\mathbb Q\), since its squared ideal is rational and the units are \(\{\pm1\}\). If \(\alpha\in\mathbb Q\) the two subsets coincide by the parity of the ramified valuations. Otherwise \(\bar\alpha=-\alpha\), which excludes the condition that \(\alpha\) reduce to a rational unit modulo the odd split prime \(p\).

For any other class in the coset, take a primitive ideal \(\mathfrak b\) of norm \(A\) prime to \(p\). As \([\mathfrak b\mathfrak a^{-1}]_Q^M=1\), there is a generator \(\alpha\) of \((\mathfrak b\mathfrak a^{-1})^M\) congruent to a rational unit at \(Q\). Then \(A_0^M\alpha\) is integral and its coefficient on \((1+\sqrt D)/2\) is divisible by \(Q\). If the coefficient is nonzero, \(|A_0^M\alpha|\ge Q\sqrt{|D|}/2\) by its imaginary part. The norm also gives \(|A_0^M\alpha|=(A_0 A)^{M/2}\). If the coefficient is zero, \(\alpha\) is rational, so at each unramified split prime the valuations of \(\mathfrak b\mathfrak a^{-1}\) at the two primes coincide. At a ramified rational prime, only the exponent modulo two matters after taking out a rational ideal. Thus \(\mathfrak b\mathfrak a^{-1}\) is a rational ideal times some \(\mathfrak r_U\). This was one of the 32 classes. In all other classes, \(A\gg_D Q^{2/M}/A_0\). In particular this lower bound applies to the leading coefficient of a reduced form whenever it is prime to \(p\), since \((1,0)\) represents it primitively. If that leading coefficient is divisible by \(p\), its entire \(y=0\) line is absent from the Euler expansion.

## Uniform estimate for the other rows

We use reduced primitive positive forms \(P(x,y)=Ax^2+Bxy+Cy^2\) of discriminant \(DQ^2\) with \(|B|\le A\le C\). The constants in \(P(x,y)\asymp Ax^2+Cy^2\), \(C\asymp Q^2/A\) and \(A\ll Q\) depend only on \(D\). The contribution of \(y\ne0\) to the absolute weighted sum for one form is \(O((\log q)^{-1/5})\), uniformly for \(Q=q,q/p\). The following proof keeps the dependence on the form explicit. [Forms representing a ring class](https://arxiv.org/pdf/1410.4915#page=15) · [Henriot's discriminant-uniform upper bound](https://arxiv.org/pdf/1102.1643#page=7) · [Erratum](https://doi.org/10.1017/S0305004114000280)

On a dyadic shell \(R\le\sqrt P<2R\) the absolute values of \(x,y\) are bounded by constants times \(H=R/\sqrt A\) and \(J=R/\sqrt C\), respectively. For a shell containing a nonzero \(y\), one has \(J\gg1\) and \(H\ge J\), giving \(O(HJ)=O(R^2/Q)\) lattice points. Summing the outer Dirichlet factor with absolute values costs at most
\[
B(t)\ll \begin{cases}(1+|\log t|)^2&t\le1,\\ t^{-4}&t\ge1,\end{cases}\qquad t=R/q.
\]
Here the small-argument bound follows from the double pole of the smoothing integral at zero and the harmonic sum over the outer indices \(k\le q/R\). The large-argument bound follows by moving the contour to the right, with a constant accommodating the fixed ratio \(Y_q/q^2\) and shell endpoints. The shells \(R<q^{3/4}\) contribute \(O(q^{-1/8})\), using the divisor bound \(|\lambda_n|\ll_\epsilon n^\epsilon\) and summing \((R/q)R^{2\epsilon}B(R/q)\) with \(\epsilon\) sufficiently small.

For \(R\ge q^{3/4}\), \(H\gg R^{1/3}\). With \(|y|\ll J\) fixed and nonzero, apply the discriminant-uniform sieve to the primitive part of \(P(X,y)\) over an interval \(|X|\ll H\), translated and split into two intervals of length and starting point of order \(H\). Their coefficient norm after translation is \(O(R^2)\), so the sieve applies with its exponent parameter \(\delta=1/10\). The content \(c_y=\gcd(A,By,Cy^2)\) divides \(\gcd(A,y^2)\), as the binary form is primitive. For the majorant \(g(\ell)=|\lambda_\ell|+1/16\), \(g(\ell^k)=k+1\) for \(k\ge2\), increasing a prime exponent by \(e\ge1\) changes the majorant by a factor at most \(C_1(e+1)\). Hence extracting the content costs at most
\[
W_A(y)=\prod_{\ell\mid A,\,\ell\mid y} C_2(1+v_\ell(y)).
\]
Good primes have the root count \(1+\eta(\ell)\), where \(\eta=(D/\cdot)\), and all exceptional primes divide \(2pDAy\). The angular prime estimate from the fixed-ideal calculation saves \((\log H)^{-1/4}\) in the sieve product. The discriminant factors and the removal of exceptional primes together cost at most a fixed constant times \(\prod_{\ell\mid Ay}(1+C_3/\ell)\). In particular the sieve bound for a row is
\[
\ll H(\log H)^{-1/4}W_A(y)\prod_{\ell\mid Ay}(1+C_3/\ell).
\]
The product over \(A\) is \(O((\log\log(3q))^{C_4})\) since \(A\ll q\), by Mertens' bound. For the product over \(y\) times \(W_A(y)\), expand the multiplicative function as a divisor sum, using successive differences of its values at every prime power. These differences are nonnegative. Thus its sum over \(1\le |y|\ll J\) is at most a constant times \(J\prod_{\ell\mid A}(1+C_5/\ell)\), since the local divisor sum contributes \(1+O(1/\ell)\) for \(\ell\mid A\) and \(1+O(1/\ell^2)\) otherwise. A large shell therefore contributes at most a constant times
\[
(\log q)^{-1/4}(\log\log(3q))^{C_6}\frac{R}{q}B(R/q).
\]
The last two factors are summable on dyadic shells. Absorb the iterated logarithms into \((\log q)^{1/20}\) to obtain the uniform bound. The same argument permits omitting the coprimality conditions on the positive majorant, so it also bounds the stipulated Euler expansion.

## The height Fourier estimate

Restrict \(A_0\le q^{1/M}\). The 32 distinguished forms at each conductor may be taken reduced for large \(q\) with first coefficient \(A_0\mathrm N\mathfrak r_U\): choose the middle coefficient of absolute value at most the first and then use the discriminant to see that the last is larger. Their \(y=0\) lines count the rational multiples of those fixed ideal representatives, with the two primitive-character weights combining to one. For every other class with a nonempty diagonal the least coefficient is \(A\gg q^{1/M}\) from the norm argument. Its line contributes \(o((\log q)^{-1/5})\), uniformly. Its absolute bound is \(O_\epsilon(A^{-1/2+\epsilon}(1+\log q)^5)\), from \(|\lambda_{A k^2}|\le\tau(A)\tau(k^2)\), \(\sum_{k\le X}\tau(k^2)/k\ll(1+\log X)^3\), and the bound \(B(k\sqrt A/q)\) for the outer Dirichlet factor and smoothing. For the tail \(k>q/\sqrt A\), split into dyadic blocks and use rapid decay. There are only \(M\) classes at each conductor.

Put
\[
C_{\mathrm{ram}}(s)=\prod_{\ell\mid D}\left(1+\chi(\mathfrak r_\ell)\frac{\lambda_\ell\ell^{-s}}{1+\ell^{-2s}}\right),\qquad F_{\mathfrak a}(s)=C_{\mathrm{ram}}(s)D_{\mathfrak a}(s).
\]
This is the sum of the 32 diagonal Dirichlet series, using \((A_0,D)=1\). At \(s=1/2\) each factor is positive, since the term added to one has absolute value at most \(2\sqrt\ell/(\ell+1)<1\). The diagonal contour calculation is uniform in this range of \(A_0\). Indeed the local ratio for exponent \(e\ge1\) at a prime \(\ell\mid A_0\) is \(\chi(\mathfrak l)^e\ell^{-es}(\lambda_{\ell^e}-\ell^{-2s}\lambda_{\ell^{e-2}})/(1+\ell^{-2s})\), with \(\lambda_{\ell^{-1}}=0\) for the recurrence. The product of their absolute values on \(\Re s=3/8\) is \(O_\epsilon(A_0^{-3/8+\epsilon})\), by the Satake bound and \(\prod_{\ell\mid A_0}(1+O(\ell^{-3/4}))\ll_\epsilon A_0^\epsilon\). Moving the contour to that line and adding the uniform estimates for the other rows gives
\[
H_q^{\mathrm{wild}}(\mathfrak a)=2F_{\mathfrak a}(1/2)\log Y_q+2F'_{\mathfrak a}(1/2)-4\gamma F_{\mathfrak a}(1/2)+O((\log q)^{-1/5}).
\]
Since \(F_{(1)}(1/2)>0\), the normalized Fourier coefficient, with \(R_{\mathfrak a}=D_{\mathfrak a}/D_{(1)}\) and \(c_F=F_{(1)}'(1/2)/F_{(1)}(1/2)-2\gamma\), is
\[
\frac{H_q^{\mathrm{wild}}(\mathfrak a)}{H_q^{\mathrm{wild}}((1))}
=R_{\mathfrak a}(1/2)+\frac{R_{\mathfrak a}'(1/2)}{\log Y_q+c_F}+O((\log q)^{-6/5}).
\]
The error is uniform in primitive \(\mathfrak a\) of the stipulated norm and coprimality. The ramified factor cancels in both local terms. This gives the same finite joint densities as the full family. It also gives their first Fourier correction directly in the wild tower. Write \(\nu_q\) for the probability measure on the primitive characters with weights proportional to their complex Heegner heights, or equivalently their derivatives by Gross–Zagier.

## A growing split-prime product as the height of one point

Let \(X=(\log\log q)/10\) and \(\mathcal S_X\) be the odd split primes up to \(X\) outside \(2pD\). Put \(k_X=|\mathcal S_X|\) and choose one ideal \(\mathfrak l\) over each \(\ell\in\mathcal S_X\). For a real \(s\ge1\), test the height distribution against the product
\[
K_X(s,\psi)=\prod_{\ell\in\mathcal S_X}\big(1-t_\ell(s)\Re\psi(\mathfrak l)\big),\qquad
t_\ell(s)=\frac{(\ell+1)\ell^{-s}}{1+\ell^{1-2s}}.
\]
Here \(0<t_\ell(s)\le1\), since with \(u=\ell^{1-s}\) the required inequality is \((1-u)(1-u/\ell)\ge0\). This makes the test nonnegative. Every Fourier term has an ideal norm at most \(\exp(X\log X)\), within the range of the uniform estimate for large \(q\). The sum of absolute coefficients is at most \(2^{k_X}\). At an individual prime, \(|R_{\mathfrak l}(1/2)|\le1\) and \(|R_{\mathfrak l}'(1/2)|\ll \ell^{-1/2}\log\ell\), uniformly in \(\ell\). The product rule for the local ratios bounds the derivative for each Fourier term by \(O(k_X)\). Consequently
\[
\mathbb E_{\nu_q} K_X(s,\psi)=
\prod_{\ell\in\mathcal S_X}\left(1-t_\ell(s)\frac{a_\ell(E_d)}{\ell+1}\right)
+O\left(\frac{2^{k_X}(k_X+1)}{\log q}\right).
\]
The main product is at least \(8^{-k_X}\) by Hasse's bound at every \(\ell\ge3\). Thus the estimate also has relative error \(O(16^{k_X}(k_X+1)/\log q)=o(1)\), uniformly in \(s\ge1\). In particular the split-prime Euler product up to \(X\) is the inverse square of this average times the inverse square of \(\prod_{\ell\in\mathcal S_X}(1+\ell^{1-2s})\), with relative error tending to zero. This follows by factoring \(1-a_\ell(E_d)\ell^{-s}+\ell^{1-2s}\) into its two displayed factors.

At \(s=1\), let \(P_q\) be a genus-projected Heegner point in the degree \(p^{m-1}\) layer, transported to \(E_d\). Project it onto the primitive rational group-ring component by multiplying by \(p-\sum_{h\in H}h\), where \(H\) is the subgroup of order \(p\) in that layer, and call the resulting point \(B_q\). This operator is \(p\) on the exact-order characters and zero on all others. Projection from the full ring class group to the tower uses a common trace factor on these characters. Write \(g_\ell\) for the Artin class of \(\mathfrak l\) in the layer. Orthogonality of Fourier components for the height pairing gives the exact identity
\[
\mathbb E_{\nu_q} K_X(1,\psi)=
\frac{\widehat h\big(\prod_{\ell\in\mathcal S_X}(g_\ell-1)B_q\big)}{2^{k_X}\widehat h(B_q)}.
\]
Indeed \(t_\ell(1)=1\) and \(1-\Re z=|1-z|^2/2\) on the circle. The uniform estimate yields the finite-level relation
\[
\boxed{\frac{\widehat h\big(\prod_{\ell\in\mathcal S_X}(g_\ell-1)B_q\big)}{2^{k_X}\widehat h(B_q)}
=\big(1+o(1)\big)\prod_{\ell\in\mathcal S_X}\frac{\#E_d(\mathbb F_\ell)}{\ell+1}.}
\]
The numerator uses one global point, and we write \(W_q\) for the boxed height ratio. It gives an arithmetic formulation of a growing prime product at the center.

## A sufficient growth bound on the global height ratio

Two bounds would suffice: \(\log W_q=O(\log\log X)\) and \(\liminf_{q\to\infty}\log W_q/\log\log X>3/4\), with \(X=(\log\log q)/10\) as above. Neither bound is established here. The implication uses a smoothed prime sum and does not need convergence of the original Euler product at 1.

Put \(r_\ell=a_\ell(E_d)/(\ell+1)\) and \(U(x)=\sum_{\ell\in\mathcal S_x}\log(1-r_\ell)\). The boxed relation gives \(U(X)=\log W_q+o(1)\). Each sufficiently large integer cutoff is attained as \(\lfloor X\rfloor\) for some \(q=13^m\), since \(X\) is increasing and its increments tend to zero. Hence the two proposed bounds transfer to \(U(x)\) for all large real \(x\). The upper bound with the eventual positive lower bound ensures the convergence and holomorphy on \(\Re w>0\) of
\[
F(w)=w\int_1^\infty U(x)x^{-1-w}\,dx.
\]
For \(\Re w>1/2\) this is the absolutely convergent series \(\sum_{\ell\,\mathrm{split}}\ell^{-w}\log(1-r_\ell)\), omitting the primes in \(2pD\). With \(u_\ell=\ell^{-w}\), factoring the split Euler polynomial at \(1+w\) gives
\[
S(1+w)=\exp\big(-2F(w)-2J(w)-2\Delta(w)\big),
\quad J(w)=\sum_{\ell\,\mathrm{split}}\log(1+\ell^{-1-2w}),
\]
where
\[
\Delta(w)=\sum_{\ell\,\mathrm{split}}
\left[\log(1-t_\ell(1+w)r_\ell)-u_\ell\log(1-r_\ell)\right].
\]
The local logs in \(J\) and \(\Delta\) are holomorphic for \(\Re w>0\) with the branches given by the power series at \(u_\ell=0\), since the Euler polynomials have no zeros for \(|u_\ell|\le1\). The linear-term difference in \(\Delta\) is \(O(\ell^{-3/2})\) there, using \(t_\ell(1+w)=u_\ell(1+1/\ell)/(1+u_\ell^2/\ell)\). All terms of degree at least three in \(r_\ell\) are also summable. The remaining quadratic difference is \(O(\ell^{-1}|u_\ell^2-u_\ell|+\ell^{-2})\), absolutely summable on compact subsets of \(\Re w>0\). The exponential identity thus extends to this half-plane under the proposed bounds on \(U\). Here \(S\) itself continues on the half-plane by dividing the complete genus factor by its inert Euler product and the finitely many omitted terms. This exponential identity would also force that function to have no zeros for \(\Re s>1\), illustrating the strength of the proposed growth bounds.

For real \(w\to0^+\), \(\Delta(w)=O(1)\): the only term requiring a bound is dominated by \(\sum_\ell(\ell^{-1-w}-\ell^{-1-2w})=O(1)\), as follows from the zeta pole. The split-prime sum has \(J(w)=\tfrac12\log(1/w)+O(1)\), by the pole of \(\zeta\) and the nonzero value of \(L(1,\eta)\). The previously computed inert factor gives \(\log|S(1+w)|=(r+1/2)\log w+O(1)\). It follows that
\[
F(w)=\left(\frac r2-\frac14\right)\log(1/w)+O(1).
\]
On the other hand, a lower bound \(U(x)\ge c\log\log x\) for all large \(x\) gives \(F(w)\ge c\log(1/w)+O(1)\), by setting \(t=w\log x\) in the defining integral. Taking \(c>3/4\) excludes \(r=2\), so the two bounds on the real logarithm of the height ratio together imply \(r=4\). [Inert Euler factor and the continued split product](congruent-heegner-height-moments-57715.md#a-height-density-formulation-of-the-two-possible-complex-orders)

## A quantitative real height bound after division

The ideal \(\mathfrak l=(89,(79+\sqrt D)/2)\) generates the pro-13 quotient. An explicit generator \(\alpha=(a+b\sqrt D)/2\) of \(\mathfrak l^{82}\) has norm \(89^{82}\), lies in \(\mathfrak l\) and avoids its conjugate, as checked by the residues \(a-79b=0\), \(a+79b=68\) modulo 89. At the two roots \(\pm69\) of \(D\) modulo 169 the ratio of the evaluations is \(25\), whose twelfth power is \(27\bmod169\). Thus its pro-13 class is nonzero modulo 13. Since \((82,13)=1\), \(\mathfrak l\) is a topological generator. [Lean arithmetic](../HeegnerHeightMoments57715.lean)

Write \(\nu_{q,89}\) for the pushforward of \(\nu_q\) under \(\psi\mapsto\psi(\mathfrak l)\). At a primitive character the lower-conductor term in the ordinary Heegner class is zero, and the ordinary unit-root power is common at that conductor. Thus this is also the distribution weighted by the Hermitian norms of the stabilized character components. With the same generator for the group-ring difference, the cubic division multiplies the Hermitian norm by \(|\psi(\mathfrak l)-1|^{-6}\).

Apply the uniform estimate to \(\mathfrak l^j\), \(1\le j\le J_q=\lfloor(\log q)/(M\log 89)\rfloor\). Its two local terms are Fourier coefficients of the limiting smooth density and its first correction. The derivatives \(|R_{\mathfrak l^j}'(1/2)|\) decay exponentially in \(j\) up to a polynomial factor by the local ratio above. The interval discrepancy between \(\nu_{q,89}\) and the limiting density is \(O(1/\log q)\) by the Erdős–Turán inequality against a smooth density. The upper and lower interval polynomials have integral error \(O(1/J_q)\) against a bounded density and their other coefficients are \(O(1/j)\). Thus the derivative term costs \(O(1/\log q)\) and the uniform coefficient error costs \(O((\log q)^{-6/5}\log J_q)\). An arc of angular radius \(K/\log q\) about the trivial phase then has mass \(\gg1/\log q\) for a fixed sufficiently large \(K\), since the density is positive there. Every primitive character has \(\psi(\mathfrak l)\ne1\), since \(\mathfrak l\) generates the quotient. [General Erdős–Turán inequality](https://doi.org/10.3792/pjaa.64.27)

It follows that
\[
\int_{|z|=1}|1-z|^{-6}\,d\nu_{q,89}(z)\gg(\log q)^5.
\]
This rules out a bounded real normalized height for the cubic division in the very branch where the integral ordinary division was established. The estimate concerns nontrivial characters. The analytic order at the untwisted point is still the original order-two versus order-four problem for \(E_{57715}\).

The regularized division also has an exact leading coefficient. For \(\delta=\delta_q\to0\) with \(\delta\log q\to\infty\),
\[
\int_{|z|=1} (|1-z|^2+\delta^2)^{-3}\,d\nu_{q,89}(z)\sim \frac{11}{75}\delta^{-5}.
\]
The discrepancy bound above replaces \(\nu_{q,89}\) by its limiting density with error \(O(\delta^{-6}/\log q)=o(\delta^{-5})\), since the periodic integrand has total variation \(O(\delta^{-6})\). For the limiting density use \(z=e^{i\delta t}\) and dominated convergence. The constant is \(\rho_{89}(1)\int_\mathbb R(1+t^2)^{-3}\,dt/(2\pi)=3\rho_{89}(1)/16\). The unnormalized local density at 1 is \((89/100)^2\), and its mean is \((89/88)(801/800)\) by the even-power generating factor, so \(\rho_{89}(1)=176/225\). The regularization quantifies the real growth at scales resolved by the height moments. [Lean checks of the rational factors](../HeegnerHeightMoments57715.lean)
