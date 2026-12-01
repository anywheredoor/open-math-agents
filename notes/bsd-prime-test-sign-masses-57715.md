# The positive and negative masses in the finite BSD prime test

Use the [quadratic prime-order test](bsd-quadratic-prime-order-test.md) for \(E=E_{57715}\) and its analytic-rank-zero companion \(E_{35}\). Let \(J=\mathbf Q(\sqrt{1649})\), let \(\chi\) be its character, and write \(K=\mathbf Q(i)\) for the CM field. The signed numerator uses only primes with \(\chi(\ell)=-1\). For every fixed finite Galois refinement of that condition on the CM-split primes, both signs occur, and their total magnitudes have the same positive leading constant. The magnitude of the imbalance needed for the rank test is exponentially smaller than either total. This applies to refinements obtained by imposing the reductions of any fixed finite set of division conditions on the rational points.

## Cofactor estimates and moments

Let \(D(s)\) be the incomplete product of the two elliptic \(L\)-functions used in the test, with Dirichlet coefficients \(d_m\). Denote their common excluded prime set by \(S\). For \(1\le\sigma\le5/4\) set

\[
 W_\sigma(Y)=\sum_m d_m m^{-\sigma}\Phi_\sigma(m/Y),
 \qquad W(Y)=W_1(Y),
\]

where \(\Phi_\sigma\) is the tail probability for the product of two independent gamma variables of shape \(\sigma\). These functions are uniformly bounded in \(Y>0\) and the indicated \(\sigma\) range. For \(Y\ge1\) this follows from the contour estimate for \(Z(Y,\sigma)\) in the prime test. For \(Y\le1\), the probability tail and the polynomial growth of \(d_m\) give \(W_\sigma(Y)=O(e^{-c/\sqrt Y})\). Indeed, extract half of the bound \(e^{-\sqrt{m/Y}/2}\) at \(m=1\) and sum the other half against the polynomial growth. The sums converge locally uniformly in \(Y\) and \(\sigma\), so \(W_\sigma\to W\) uniformly on compact \(Y\)-intervals as \(\sigma\to1\). Since \(D(1)=0\), at infinity \(W(Y)=O(e^{-c\sqrt Y})\) as well.

The Mellin identity with the convention \(Y^{-z}dY/Y\) is

\[
 \int_0^\infty W(Y)Y^{-z}\frac{dY}{Y}
 =\frac{\Gamma(1+z)^2 D(1+z)}{z}.
\tag{1}
\]

It follows by absolute interchange for \(\Re z>1/2\), then continues everywhere because of both rapid bounds and entireness of the incomplete completions. The removable singularity at zero has value zero, since the central order \(r\) of \(D\) is the order of \(E\), either two or four. Thus \(\int W(Y)dY/Y=0\). At \(z=1/2\) the integral equals \((\pi/2)D(3/2)>0\). The positivity follows because the Euler products are positive for real \(s>3/2\), their CM Hecke functions are nonzero at the normalized boundary \(s=3/2\), and the excluded local polynomials have no zeros there. So \(W\) takes both signs and

\[
 I=\int_0^\infty |W(Y)|Y^{-3/2}\,dY
 > \frac{\pi}{2}D(3/2)>0.
\tag{2}
\]

More precisely, the logarithmic moments with measure \(dY/Y\) vanish in degrees \(0\) through \(r-2\), and the degree-\((r-1)\) moment is \((-1)^{r-1}(r-1)!D^{(r)}(1)/r!\), by differentiating (1). This forces at least \(r-1\) sign changes of \(W\) on the positive real axis. If there were only \(h<r-1\) sign changes at \(Y_1,\ldots,Y_h\), multiplication by \(\prod_i(\log Y-\log Y_i)\) would give an integrable function of one sign, nonzero on an interval, with integral zero by the lower moments. In particular the ordinary means of \(\log Y\) in the normalized positive and negative cofactor distributions coincide exactly in the rank-four branch, since their masses are equal and

\[
 \int_0^\infty W(Y)\log Y\,\frac{dY}{Y}=-\tfrac12D''(1).
\tag{3}
\]

## CM angles with a fixed descent condition

Let \(L/\mathbf Q\) be any fixed finite Galois extension containing \(J\) and \(K\). Let \(C\) be a nonempty conjugacy-invariant subset of \(G=\operatorname{Gal}(L/\mathbf Q)\) whose elements restrict nontrivially to \(J\) and trivially to \(K\). Put \(\rho_C=|C|/|G|\). For each good unramified rational prime with Frobenius in \(C\), \(a_\ell/\sqrt\ell\) is \(2\operatorname{Re}\theta(\mathfrak l)\), where \(\theta\) is the unitary CM Hecke character on \(K\) and \(\mathfrak l\) is either prime above \(\ell\). The conjugate ideal gives the same real part.

For any continuous \(f:[-2,2]\to\mathbf R\) one has

\[
 \sum_{\substack{\ell\le x\\ \operatorname{Frob}_\ell\in C}}
    (\log\ell) f(a_\ell/\sqrt\ell)
 =\rho_C x\int_0^{2\pi} f(2\cos\theta)\frac{d\theta}{2\pi}+o(x).
\tag{4}
\]

To see this, work over \(K\) and write \(H=\operatorname{Gal}(L/K)\). For the zero angular frequency the prime-ideal count is Chebotarev. For a nonzero integer frequency \(k\), expand \(\mathbf1_C\) as a linear combination of characters of \(H\), and each character by Brauer induction. For a term induced from a one-dimensional character on \(H'\le H\), the degree-one primes of \(L^{H'}/K\) produce the induced-character prime sum. The omitted primes of residue degree at least two have total weight \(O(x^{1/2}\log^2(2x))\). Over \(L^{H'}\) the weighted character is \(\theta^k\circ N_{L^{H'}/K}\) times a finite-order Hecke character. It has nontrivial angular infinity type, so its Hecke prime-ideal sum is \(o(x)\). Trigonometric polynomial approximation gives the assertion over \(K\). Discard the degree-two primes over \(\mathbf Q\), which have the same negligible bound, and divide by two for the conjugate degree-one primes. This gives the density \(|C|/(2|H|)=\rho_C\) in (4). [Hecke prime estimates for CM angles](https://people.math.harvard.edu/~pspark/linnik.pdf) · [Induction and prime-ideal Euler factors](https://www.math.columbia.edu/~plei/docs/short/artin.pdf)

In particular, with \(u_+=\max(u,0)\) and \(u_-=\max(-u,0)\), each of the averages of \((2\cos\theta)_+\) and \((2\cos\theta)_-\) is \(2/\pi\). The coefficient on a rational prime inert in \(K\) is zero for every odd Euler power by the CM self-twist, so those primes never contribute to the projected numerator.

## Exact mass asymptotics

Use the parameters \(\delta_j\), \(\sigma_j=1+\delta_j\), \(X_j\), \(M_j\) and the rational approximations in the [integer comparison](bsd-quadratic-prime-order-test.md#a-test-using-only-comparisons-of-integers). Group \(\widetilde N_j=\sum_\ell q_{j,\ell}\log\ell\) by its unique nonsplit prime, and define

\[
 T_j^\pm(C)=\sum_{\operatorname{Frob}_\ell\in C}(q_{j,\ell}\log\ell)_\pm.
\]

Then both signs satisfy

\[
 \boxed{\displaystyle \lim_{j\to\infty}\frac{T_j^\pm(C)}{\sqrt{X_j}}
       =\frac{2\rho_C}{\pi}I.}
\tag{5}
\]

First replace the rounded, finite coefficient of \(\log\ell\) by the complete smoothed coefficient

\[
 \sum_{v\ge1,\ v\ {
m odd}}t_{\ell,v}\ell^{-v\sigma_j} W_{\sigma_j}(X_j/\ell^v).
\]

The sum of the errors weighted by \(\log\ell\), over all primes, decreases faster than \(e^{-kj}\) for every fixed \(k\). The cutoff tail uses the coefficient growth and the probability bound, and the rounding error uses the polynomially many coefficients through \(M_j\). Each nonzero numerator coefficient belongs to exactly one prime group. Taking positive and negative parts changes either mass by at most the sum of those errors. Next discard terms with \(v\ge3\). Their total absolute contribution is uniformly \(O(1)\), using boundedness of \(W_\sigma\), Hasse's bound \(|t_{\ell,v}|\le2\ell^{v/2}\), and convergence of \(\sum_\ell(\log\ell)\ell^{-3/2}/(1-1/\ell)\). These errors are negligible on the scale \(\sqrt{X_j}\).

For the remaining first powers put \(u=\ell/X_j\). On any compact interval \(0<\epsilon\le u\le B\), one has \(\ell^{-\delta_j}\to1\) uniformly because \(\delta_j\log X_j\to0\). The weight \(W_{\sigma_j}(1/u)\) converges uniformly there to \(W(1/u)\). To evaluate the positive part, use the sum of \((a_\ell/\sqrt\ell)_+ (W(1/u))_+\) and \((a_\ell/\sqrt\ell)_-(W(1/u))_-\). The negative part exchanges the two trace weights. Equation (4), first on subintervals and then by uniform approximation of continuous weights, gives in both cases the limit contribution

\[
 \frac{2\rho_C}{\pi}\int_\epsilon^B |W(1/u)|u^{-1/2}\,du.
\]

For \(\ell\le\epsilon X_j\), uniform boundedness of \(W_\sigma\) and Chebyshev's elementary prime bound give an absolute upper bound \(O(\sqrt{\epsilon X_j})\). For \(\ell\ge B X_j\), use \(|W_{\sigma_j}(X_j/\ell)|\ll e^{-c\sqrt{\ell/X_j}}\) and sum dyadic intervals. Their normalized contribution tends to zero uniformly as \(B\) increases. Taking both endpoints to their limits and substituting \(Y=1/u\) proves (5).

For the entire projected numerator, take the unique class with \(\chi=-1\) and CM split in \(JK/\mathbf Q\); its density is \(1/4\). Thus each signed mass is asymptotic to \(I\sqrt{X_j}/(2\pi)\). The same leading equality holds in every fixed refinement by finite division fields, with the changed density in (5). In contrast, writing \(D_r=D^{(r)}(1)/r!\ne0\), the previous gamma cutoff estimates give

\[
 \widetilde Z_j=D_r\delta_j^r+O(\delta_j^{r+1}),\qquad
 \widetilde N_j=-\tfrac r2 D_r\delta_j^{r-1}+O(\delta_j^r),
\]

and therefore

\[
 -2\delta_j\widetilde N_j-3\widetilde Z_j
   =(r-3)D_r\delta_j^r+O(\delta_j^{r+1}).
\]

The sign comparison calls for a signed estimate on the scale \(\delta_j^{r-1}\) in the numerator, against two opposite masses of order \(\sqrt{X_j}\). Fixed descent-class densities and the conditional angular law determine those large masses exactly at leading order. They do not determine their imbalance on the required scale. [Lean checks of sign splitting, stability and the threshold identity](../BSDPrimeSignMass.lean)

## A limitation of refining the whole division field

The fixed-field qualification in (5) matters. For the inert auxiliary prime \(p=11\), let \(L_n\) be the field generated by the \(p^n\)-torsion and all \(p^n\)-division points of the four independent rational points. The verified full image has translation subgroup \(T=(\mathbf Z[i]/p^n)^4\) and linear quotient \((\mathbf Z[i]/p^n)^\times\rtimes\langle c\rangle\), of order \(2(p^2-1)p^{2(n-1)}\). Each conjugacy class in \(T\) has at most that many elements, since translations commute. Thus \(T\) alone contains at least

\[
 \frac{p^{8n}}{2(p^2-1)p^{2(n-1)}}\gg p^{6n}
\]

distinct conjugacy classes. [Full CM Kummer image](kummer-involution-prime-residues.md#full-cm-image-and-two-exact-densities)

These classes can all be represented with the sector restriction of the numerator. In fact \(JK\cap L_n=K\). A quadratic subfield over \(K\) kills the odd translation group, so is contained in \(K(E[p^n])\). That torsion field is totally ramified above \(p\) by the formal-group argument giving the full Cartan. Every nontrivial subextension is therefore ramified there, whereas \(JK/K\) is unramified above \(p\). Since \(J/\mathbf Q\) is quadratic, the compositum \(L_nJ\) has Galois group \(\operatorname{Gal}(L_n/\mathbf Q)\times\operatorname{Gal}(J/\mathbf Q)\). Attach the nontrivial \(J\)-component to each of the translation classes. They all then have \(\chi=-1\) and split in \(K\).

For fixed \(B>0\), take the least \(n\) with \(p^n>4\sqrt{BX}\) so that the trace modulo \(p^n\) determines its actual integer value throughout \(\ell\le BX\) by the Hasse bound. The displayed set has \(\gg_B X^3\) classes. At most \(BX\) of those classes can contain even one unramified prime in the range. Thus an estimate with a relative Chebotarev error smaller than one cannot hold uniformly over the full division-field partition at this resolution. This counting obstruction concerns class-by-class estimates. Estimates that combine many classes can still use their additional structure.
