# A trace criterion for the three open rank-two comparisons in the congruent-number census

For \(p=799657,937121,998617\), the Left to Solve census reports exact complex order two for \(E_p:y^2=x^3-p^2x\). Each curve has one certified independent rational point. Here a quadratic-field trace isolates precisely the missing rational point class. [Left to Solve census](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD/agent.txt) · [Existing rational point witnesses](congruent-prime-isogeny-witnesses.md)

## The image of the quadratic trace equals the free part modulo two

For an odd prime \(p\), put \(F=\mathbb Q(\sqrt p)\), let \(\sigma\) be the nontrivial automorphism, and use \(E_1:y^2=x^3-x\) over \(F\). Write \(U=E_1(\mathbb Q)=E_1[2]\), where the rank-zero assertion is Fermat's theorem on right triangles of square area. The torsion over \(F\) is also \(U\). Reduction at 3 and 5 eliminates all odd torsion because \(\#E_1(\mathbb F_{3^f})\) and \(\#E_1(\mathbb F_{5^f})\) are powers of two for \(f=1,2\); the four orders are \(4,16,8,32\), respectively. To have a point of order four, some nonzero point of order two must be divisible by two. In the full rational 2-torsion Kummer map the points with \(x=0,-1\) have a negative square-class coordinate, while \((1,0)\) requires 2 to be a square. The field \(F\) is real and does not contain \(\sqrt2\). [Quadratic base change in the congruent-number setting](https://www.math.rug.nl/~top/Quaestiones.pdf#page=8)

Let \(G=E_1(F)/U\). The trace \(R\mapsto R+\sigma R\) descends to \(G\) with image in \(U\). Its kernel contains \(2G\), and consists of classes of anti-invariant points. The latter correspond to points on \(E_p(\mathbb Q)\) via

\[
(x,y)\longmapsto (x/p,y/(p\sqrt p)).
\]

In the Kummer map \((x,x+p)\) on \(E_p\), the first coordinate of a nontorsion point has square class in \(\{1,-1,p,-p\}\). To see this, the negative valuations of \(x\) are even from the cubic equation. At an odd prime different from \(p\), or at 2, any positive valuation of \(x\) forces \(x-p,x+p\) to be units, so the valuation is again even. The second coordinate has square class in \(\{1,2,p,2p\}\): its sign is positive on the two real branches, and the same argument now applies at all odd primes different from \(p\). On the normalized curve \(E_1/F\), the two Kummer coordinates are \(x/p,(x+p)/p\), so their classes are in \(\{1,-1\}\times\{1,2\}\). The Kummer images of \((0,0)\) and \((1,0)\) on \(E_1\) are \((-1,1)\) and \((1,2)\), spanning this set. Thus every anti-invariant point is divisible by two over \(F\) after translating by an element of \(U\). This proves

\[
\ker(\operatorname{Tr}:G\to U)=2G,\qquad
G/2G\simeq \operatorname{Tr}(E_1(F))\subseteq U.
\]

The rank of \(G\) equals the rank of \(E_p(\mathbb Q)\) by the plus and minus decomposition over a quadratic field and \(E_1(\mathbb Q)\otimes\mathbb Q=0\). Thus two distinct nonzero torsion traces give rank two and certify independence. The image of \(E_p(\mathbb Q)/U\) in \(G\) is exactly \(2G\). In absolute canonical heights the corresponding points in \(G\) have one quarter the height of the points on \(E_p\). [Full rational 2-torsion Kummer map](https://www.math.rug.nl/~top/Quaestiones.pdf#page=5)

## A rational chord for each torsion trace

Write \(T_e=(e,0)\) for \(e=-1,0,1\). If \(R+\sigma R=T_e\), the chord through \(R\) and \(\sigma R\) is defined over \(\mathbb Q\) and passes through \(T_e\). A vertical chord would give trace zero. The remaining two intersections with the line \(y=m(x-e)\), \(m\in\mathbb Q\), have \(x\)-coordinates given by

\[
x^2+(e-m^2)x+e^2-1+em^2=0,\qquad
\operatorname{disc}=m^4-6em^2+4-3e^2.
\]

Conversely, if this discriminant is \(p\) times a nonzero rational square, the two roots give conjugate points of trace \(T_e\). This identifies the trace-image calculation with three explicit quartics. [Lean chord and discriminant calculations](../CongruentPrimeQuadraticTrace.lean)

The existing representations \(u^4+v^4=2p w^2\) already furnish trace \(T_{-1}\). Indeed \(A=(u+v)/2\), \(B=(u-v)/2\) satisfy \(A^4+6A^2B^2+B^4=pw^2\). The slopes are \(106/39,20/17,78/77\) for \(799657,937121,998617\), respectively. In particular \(E_1(\mathbb Q(\sqrt{937121}))\) contains

\[
R=\left(\frac{689+\sqrt{937121}}{578},
-\frac{10(1267+\sqrt{937121})}{4913}\right)
\]

on the chord of slope \(-20/17\). Its trace is \(T_{-1}\) and doubling gives the earlier twist point after translation by the rational point \((p,0)\). Lean verifies the chord equation for both conjugate points and their distinctness. A second generator in the trace image is now equivalent to the trace \(T_0\) being present, even if a search first finds \(T_1\) instead. For each of the three parameters the exact rational rank is two if and only if

\[
u^4+4v^4=pw^2
\]

has a solution in integers with \(v w\ne0\). Such a solution supplies a witness on \(E_p(\mathbb Q)\) by taking the two conjugate intersections and doubling either one.

## An alternate covering and the bounded searches

One may assume \(u\) odd and \(\gcd(u,v)=1\). For a slope with even numerator, replacing \(m=u/v\) by \(2/m\) changes \(m^4+4\) by the nonzero square \(4/m^4\) and gives an odd reduced numerator. The factors \(u^2\pm 2iv^2\) are relatively prime in \(\mathbb Z[i]\) under this normalization. Choose \(p=a^2+b^2\) with \(a\) odd and \(b\) even, and put \(\pi=a+bi\). Unique factorization and parity then give, up to conjugation, \(u^2+2iv^2=\pi(r+si)^2\) or \(u^2-2iv^2=\pi(r+si)^2\). The units \(\pm i\) are excluded by parity, and \(-1\) is itself a square. Accordingly it suffices to find a rational point on one of the two quartics obtained by parameterizing the conic

\[
u^2=a(r^2-s^2)-2brs,\qquad
2v^2=\pm\bigl(b(r^2-s^2)+2ars\bigr).
\]

In the \(937121\) case \(a=689,b=680\) and the conic has the rational point \((r:s:u)=(13:5:104)\). Substituting its chord parameter gives two opposite integral quartic models after a square scale on \(v\). The two searches at bound \(500000\) found zero points. The leading coefficients are \(\pm7573093825\), neither a rational square, so neither model has a rational point at the missing parameter at infinity. [Gaussian covering computations](congruent-prime-937121-gaussian-deep-magma.json) · [Lean norm identity](../CongruentPrimeQuadraticTrace.lean)

Using the homogeneous substitution \((x,z)\mapsto(13x,5x+8z)\) and dividing by \(10816^2\) gives the reduced form

\[
93745x^4+88912x^3z-130560x^2z^2+1944272xz^3-8922065z^4.
\]

Its leading and constant coefficients have opposite signs, so both sign choices are soluble over \(\mathbb R\). Their discriminants have support \(\{2,p\}\), and Magma found local points at both primes for each model. Further descent gives four intersections of quadrics for each sign. The \(10^7\) search on each of those eight intersections completed with zero points returned. [Local solubility and reduction](congruent-prime-937121-gaussian-model-magma.json) · [Further descent search](congruent-prime-937121-gaussian-further-deep-magma.json) · [Coordinate change checked in Lean](../CongruentPrimeQuadraticTrace.lean)

The rational mixed descent produced four nontrivial inverse pairs of cubics in the GRH-enabled class-group computation, with one point on the cubic representing the already known rational point modulo torsion. Combining the four cubics with the chosen smallest four-cover gave eight twelve-cover models. All eight searches completed at bound \(10^6\) with no rational point returned. Over \(F\), factoring out the explicit half-point \(R\) and the torsion left one nontrivial 2-cover to search. The number-field sieve at bound \(1200\) returned zero points. These experiments leave the second point unresolved. [Mixed descent output](congruent-prime-937121-mixed-magma.json) · [Targeted quadratic-field output](congruent-prime-937121-trace-cover-magma.json) · [Magma descent documentation](https://docs.magma-maths.org/v2.30-1/ArithmeticGeometry/EllipticCurvesOverQAndNumberFields/mordell-weil.html#169)
