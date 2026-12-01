# Mixed finite characters over the small companion field

Let \(E:y^2=x^3-57715^2x\) and \(F=\mathbf Q(\sqrt{-11543})\). Work at \(p=13\) or \(29\). Write \(\Lambda=\mathbf Z_p[[U,V]]\) in cyclotomic and anticyclotomic coordinates. The [first height calculation](congruent-small-companion-pencil-57715.md) supplies a rank-five integral ordinary Selmer differential with determinant \(f\), first homogeneous term \(C U^3(U^2-\lambda V^2)\), \(C\in\mathbf Z_p^\times\), and \(\lambda\) a unit with nonsquare reduction. Its coefficient of \(V\) has rank two with primitive off-diagonal vector. We use the same Selmer control and CM main conjecture as in that calculation. At finite characters, a nonzero determinant implies a nonzero complex central value through Katz interpolation.

## Two-variable factorization

The ideal \((f)\) is preserved by simultaneous inversion of the generators via ordinary Selmer duality, and by inversion of the anticyclotomic generator via conjugation over the rational field. The local conditions used here are the self-dual ordinary conditions at the two split primes over \(p\). For the duality framework see [Nekovář, Selmer complexes](https://www.numdam.org/item/AST_2006__310__R1_0.pdf).

Use odd coordinates \(X=((1+U)-(1+U)^{-1})/2\) and \(Y=((1+V)-(1+V)^{-1})/2\). Both changes are integral with linear coefficient 1. Inversion of either generator now changes the sign of its coordinate. The degree-five leading term determines the constant terms of the units relating each transformed \(f\) to \(f\). Project \(f\) to odd parity in \(X\) and even parity in \(Y\) by taking \((f(X,Y)+f(X,-Y)-f(-X,Y)-f(-X,-Y))/4\). The projection is \(f\) times a series with constant term 1, so it generates the same ideal.

Assign weights 2 and 1 to \(U\) and \(V\). A unimodular row change puts the coefficient matrix of \(V\) in two rows. The degrees of those two rows are at least 1, and the other three have degrees at least 2. The determinant has weight at least 8. This bound persists under multiplication by a unit, the odd coordinate changes, and the parity projection.

Write the projected generator as \(Xg(Z,W)\) with \(Z=X^2\), \(W=Y^2\). Then \(g\) has weight at least 6 and leading term \(CZ(Z-\lambda W)\) in total \((Z,W)\)-degree 2. Weierstrass preparation in \(Z\) over \(\mathbf Z_p[[W]]\) writes \(g\) as a unit times \(Z^2+B(W)Z+A(W)\). The weights give \(A(W)\in W^3\mathbf Z_p[[W]]\), and the leading term gives \(B(W)=-\lambda W+O(W^2)\). After substituting \(Z=Wz\) and dividing by \(W^2\), the two simple roots at \(W=0\) are \(0,\lambda\). They lift over \(\mathbf Z_p[[W]]\). Thus for some integral series \(c,m\),

\[
 f=X\cdot\text{unit}\,(X^2-Y^2c(Y^2))(X^2-Y^4m(Y^2)),\qquad c(0)=\lambda .
\]

At a mixed finite character the coordinates lie in a totally ramified \(p\)-power cyclotomic field. The first quadratic factor is nonzero since \(c(Y^2)\) reduces to the nonsquare \(\bar\lambda\) in its residue field \(\mathbf F_p\). Consequently a mixed zero requires \(X^2=Y^4m(Y^2)\). The normal derivative on the anticyclotomic axis is \(Y^6m(Y^2)\) times an integral unit.

## Finiteness on the entire plane

[Monsky's zero-set theorem](https://doi.org/10.1007/BF01450672) makes the finite-character zero locus of \(f\) a finite union of flats. In this rank-two application the proper flats are points and loci \(\chi_c^u\chi_a^v=\xi\), with \(u,v\in\mathbf Z_p\) not both zero and \(\xi\in\mu_{p^\infty}\). The factor \(X\) gives the anticyclotomic flat. To exclude other one-dimensional flats, use the two nonvanishing tests from the first height calculation. There are no nontrivial roots with cyclotomic conductor at least anticyclotomic conductor. Also every substitution \((U,V)=((1+T)^a-1,(1+T)^b-1)\) with \(a\ne0\) has a nonzero determinant of order five at \(T=0\).

If \(u=0\), fix an anticyclotomic root satisfying the relation and choose an arbitrarily high-order cyclotomic root. If \(u\ne0\) and either \(\xi\ne1\) or \(u\notin\mathbf Z_p^\times\), a nontrivial pure cyclotomic root satisfies the relation since raising to \(u\) on \(\mu_{p^\infty}\) is surjective and has nontrivial kernel when \(p\mid u\). Both cases contradict the first test. In the remaining case \(u\) is a unit and \(\xi=1\). The flat is the full torsion of the line with \((a,b)=(-v/u,1)\). For \(v\ne0\) the second test and one-variable Weierstrass preparation exclude identically vanishing at those infinitely many torsion points. Therefore the entire determinant has only finitely many zeros with nontrivial cyclotomic component. By the interpolation implication, all but finitely many such complex central values are nonzero.

On a primitive line \((a,b)\) with \(a\ne0\), let \(t=v_p(a)\). The first \(t\) layers are anticyclotomic. Every new finite character thereafter has nontrivial cyclotomic component. If \(N\) bounds the conductor depths of the finitely many mixed exceptions, the Mordell–Weil ranks stabilize after layer \(\max(t,N)\) by ordinary Selmer control. The complex analytic ranks stabilize there by Artin formalism. If \(t>0\), then \(b\) is a unit, and the mixed characters beyond the common anticyclotomic prefix have depth difference \(n_{\rm anti}-n_{\rm cyc}=t\). Hence only finitely many positive \(t\) can support any additional rank growth beyond that prefix.

## A conductor test and the limits of the first height data

Suppose \(m\ne0\) has \(p\)-content \(\mu\) and \(m/p^\mu\bmod p\) has order \(k\). For sufficiently large anticyclotomic depth \(n\), the first coefficient of unit size controls \(m(Y^2)\), giving valuation \(\mu+2k/e_n\), where \(e_n=(p-1)p^{n-1}\). Indeed, earlier coefficients are divisible by \(p\), and all later terms have strictly larger valuation. A mixed zero of cyclotomic depth \(d\ge1\) requires \(d<n\), and comparison of valuations gives

\[
 2p^{n-d}=4+2k+\mu (p-1)p^{n-1}.
\]

This forces \(\mu=0\), since \(p^{n-d}\le p^{n-1}\). Then \(2+k=p^{n-d}\), so \(k\ge p-2\). The first possible nonzero normal derivative degree modulo \(p\) at such a cancellation is \(2p+2\), which is 28 at 13 and 60 at 29. The numerical implications are formalized in `CongruentTiltedPrimeSlopes.lean`. At a tilted line of depth difference \(t>0\), reduction modulo \(p\) gives \(\operatorname{ord}_T\bar X=p^t\) and \(\operatorname{ord}_T\bar Y=1\). Off the equality \(2p^t=4+2k\), the specialized determinant has \(\mu_{\rm line}=0\) and \(\lambda_{\rm line}=p^t+2+\min(2p^t,4+2k)\), taking \(k=\infty\) if \(m\bmod p=0\).

If a unit coefficient of \(m\) occurs before index \(p-2\), all mixed roots are excluded. In this case \(\mu=0\), \(k<p-2\), and each possible mixed zero already has \(n\ge2\). Since \(2k<e_2\), the valuation formula holds for every such \(n\).

The constant \(m(0)\) can be extracted without determining the full determinant. In the source and target bases split off the two-dimensional unimodular first anticyclotomic block \(A\). The other three dimensions carry the restriction \(H_K\) of the cyclotomic height to the kernel of the first anticyclotomic height. This restriction is unimodular because \(vH^{-1}v^t\) is a unit. Write \(B_K\) for the coefficient of \(Y^2\) on the three-dimensional block. In the weight calculation the two off-diagonal blocks start at weight 2, so eliminating them via the inverse of the leading block \(YA\) only changes weights 3 and higher. Equivalently one can use the matrix formed by substituting \((X,Y)\mapsto(s^2X,sY)\) and eliminate the two-dimensional block over the fraction field in \(X,Y\), then compare the coefficient of \(s^8\). The determinant in weight 8 is

\[
  Y^2\det(A)\det(XH_K+Y^2B_K).
\]

The ratio of the coefficients of \(XY^6\) and \(X^3Y^2\) is therefore \(\operatorname{tr}(\operatorname{adj}(H_K^{-1}B_K))\), using the quadratic elementary symmetric polynomial in a three-by-three matrix. Comparison with the factorization gives

\[
  m(0)=-\operatorname{tr}(\operatorname{adj}(H_K^{-1}B_K)).
\]

A unit value of this single expression settles nonvanishing for every mixed finite character. The first-height data determine \(H_K\) and leave \(B_K\) undetermined. The [subsequent conductor-five trace calculation](congruent-small-companion-cubic-57715.md) proves that the expression is a unit at 13, using the radical vector of the second height and its nonzero cyclotomic self-height.

The first height data alone cannot bound the depths of the exceptional points uniformly. Fix \(n>d\ge1\), set \(j=n-d\), and take \(Y_n=(\zeta_{p^n}-\zeta_{p^n}^{-1})/2\). Its square generates the subfield fixed by inversion because its valuation has denominator \(e_n/2\). The minimal polynomial \(P_n(W)\) of \(Y_n^2\) is Eisenstein. Write \(q(Y)=Y+\sqrt{1+Y^2}\) with constant term 1 and set \(S_j(Y)=(q(Y)^{p^j}-q(Y)^{-p^j})/2\). It is odd and integral, with linear coefficient \(p^j\). Then

\[
 \psi(Y)=S_j(Y)-\frac{p^j}{P_n(0)}YP_n(Y^2)\in Y^3\mathbf Z_p[[Y]].
\]

It takes \(Y_n\) to \((\zeta_{p^n}^{p^j}-\zeta_{p^n}^{-p^j})/2\), the corresponding odd coordinate of depth \(d\). Thus \(X(X^2-\lambda Y^2)(X^2-\psi(Y)^2)\) has the prescribed first height term up to \(C\), the parity and weight bounds, and a mixed zero at any chosen \(n>d\ge1\). This is a power series example of the need for higher-height data.

These results concern specialization of the two-variable ordinary Selmer determinant. The exact complex vanishing \(L''(E,1)=0\) in the rational rank-four test remains open.
