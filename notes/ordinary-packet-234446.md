# Exact ordinary 13-adic order for 234446.a1

The ordinary 13-adic L-function of 234446.a1 has the form $T^4U(T)$ with $U\in\mathbb Z_{13}[[T]]^\times$. The first wild-layer certificate below is independently reproducible. Together with the proved finite Mazur–Tate augmentation inclusion, it gives this order without assuming complex BSD or a conjectural 13-primary Tate–Shafarevich group.

## Exact first wild-layer certificate

Let $E=[1,-1,0,-79,289]$, $N=234446=2\cdot117223$, $p=13$, and $M=169$. The discriminant is $4\cdot117223$, with $c_4$ coprime to it, so the curve is semistable, and the reduction at 13 is good. The exact count $|E(\mathbb F_{13})|=20$ gives $a_{13}=-6$. Its unit root $\beta$ is characterized by $X^2+6X+13=0$ and $\beta\equiv7\bmod13$. [Curve data and the normalized newform](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1)

The curve is optimal in its singleton rational isogeny class. Independently, at 2, 3, 5, and 7 the Frobenius polynomials at auxiliary good primes 3, 5, 3, and 5 respectively have no root modulo the corresponding isogeny prime, as checked in Lean. At primes at least 11 one can apply Mazur's semistable surjectivity theorem. The semistable Manin constant is 1. For the modular-symbol primitive
$$
\lambda(a/M)=2\pi\int_0^\infty f(a/M+iy)\,dy,
$$
the cusp $a/M$ is equivalent to 0 and the central value $\lambda(0)=L(E,1)$ is zero. The latter follows from rank at least four and the rank-zero theorem of Kolyvagin. Hence the symbol differs from zero by a period of $E$, and $2\operatorname{Re}\lambda(a/M)/\omega^+$ is integral, where $\omega^+$ is the least positive real period. This integrality also follows by adding the conjugate period. The factor of 2 is a 13-adic unit. [Semistable Manin constant](https://www.imo.universite-paris-saclay.fr/~kestutis.cesnavicius/Manin-semistable.pdf)

The program ordinary_packet_234446.py computes the exact symbol multiples as follows.

- It obtains each good local trace using exact point orders of reductions of the rational points in the short model $Y^2=X^3-1267X+17230$. Baby-step/giant-step finds a multiple of the point order in Hasse's interval, and removing its prime factors gives the order. If the least common multiple of the tested orders leaves only one possible group order in that interval, the trace is determined. Otherwise the code counts points directly. It also compares every coefficient through 6000 with the separate direct-count implementation.
- At modulus $169$ the symmetric Atkin–Lehner split uses phases $a$ and $-(aN)^{-1}$ and decay $q=\exp(-2\pi/(169\sqrt N))$. For each residue class it sums $a_nq^n/n$ through $220000$ in directed integer intervals. Both missing tails together are bounded by $4q^{220001}/(1-q)$ since $|a_n/n|\le d(n)/\sqrt n\le2$. Cosines are bounded by consecutive alternating rational Taylor sums.
- In the short coordinates $X=4x-1,\ Y=8y+4x$, the original Neron differential is $dX/Y$. If the three cubic roots are $e_1>e_2>e_3$, the least positive real period is $2\pi/\operatorname{AGM}(\sqrt{e_1-e_3},\sqrt{e_1-e_2})$. Directed bisection, square-root bounds, and the arithmetic/geometric-mean brackets enclose it.
- Each of the 156 intervals for $2\operatorname{Re}\lambda(a/169)/\omega^+$ contains exactly one integer. The largest interval width is approximately $0.0064623$. Project units modulo 169 to the order-13 quotient with generator 14, and add the integer multiples over its thirteen classes.

The resulting projected masses in half-period units are
$$
(12,24,12,-8,-24,-20,8,20,20,8,-20,-24,-8).
$$
For the Taylor variable $T=[14]-1$, the exact coefficients of degrees 0 through 4 are
$$
(0,-312,-1716,-5772,-12976)\equiv(0,0,0,0,11)\pmod{13}.
$$
Lean verifies these integer calculations, the unit-root residue, and the separate finite-field counts at 3, 5, and 13.

## From finite Mazur–Tate inclusion to the ordinary analytic order

By Bullach–Honnor, Corollary 1.9(a), the rank-four semistable non-CM curve has fourth augmentation over $\mathbb Z_{13}$ in all real cyclotomic packets. The same is true in their projections to the cyclic wild quotients. This only needs four independent rational points, which are already checked in the local rank-four descent. [Bullach–Honnor, Corollary 1.9(a)](https://dominikbullach.github.io/MazurTate.pdf)

Use the ordinary stabilized numerator $\Theta_n-\beta^{-1}\nu\Theta_{n-1}$, for $\Theta_n$ at conductor $13^{n+1}$ projected to the degree-$13^n$ layer and $\nu$ the lift sum. Transfer carries the lower fourth augmentation into the upper fourth augmentation. This follows by multiplying a lift sum by a lifting generator of the cyclic group and using equivariance. The ordinary normalization by powers of $\beta$ multiplies by units. In degree 13 the transfer correction vanishes after wild projection: the lower projected group is trivial, and its mass is zero by the norm law and $L(E,1)=0$. Thus the first wild projection of the ordinary measure is a unit multiple of the computed packet.

In $\mathbb Z_{13}[[T]]$ the inverse limit of the fourth augmentation inclusions gives the first four coefficients exactly zero. In fact the lower coefficients of $(1+T)^{13^n}-1$ through degree 3 are divisible by $13^n$, so the first four coefficients of the measure are divisible by arbitrarily high powers of 13. The first projection modulo 13 has relation $(1+T)^{13}-1=T^{13}$, and its degree-four coefficient is nonzero. This proves $L_{13}(E,T)=T^4U(T)$ up to the fixed period normalization by a unit, with $\mu=0$ and $\lambda=4$. Lean checks the all-prime-power divisibility implication and the factorization of the power series once the coefficient congruences and degree-four unit are supplied.

## The entire pure 13-power tower

Let $K_n$ be the degree-$13^n$ layer of the cyclotomic $\mathbb Z_{13}$-extension, and let $X$ be the ordinary Selmer dual at the infinite layer. Kato's integral divisibility applies by semistability and surjectivity at 13, so the characteristic series of $X$ divides $T^4$ up to a unit. Residual surjectivity gives no 13-power torsion over the pro-13 cyclotomic extension, and the restriction maps on the finite-layer Selmer groups are injective by inflation–restriction. Greenberg's Proposition 4.14 gives no nonzero finite submodule of $X$. Thus $X$ is finite free over $\mathbb Z_{13}$ of rank at most four. The injection from the base Selmer group into the infinite invariants and the base Mordell–Weil rank bound force $X/TX$ to have rank at least four. It follows that $X$ has rank four and $TX=0$. This also gives the characteristic ideal exactly $(T^4)$. [Kato's integral divisibility in Stein–Wuthrich, Theorem 7.3](https://wstein.org/papers/mcom2649-iwasawa-alg.pdf) · [Greenberg, Proposition 4.14](https://arxiv.org/pdf/math/9809206)

At each finite layer its Selmer group injects into $(\mathbb Q_{13}/\mathbb Z_{13})^4$, and contains a divisible Kummer subgroup of corank at least four. That subgroup already equals the ambient group, by duality for finite free $\mathbb Z_{13}$-modules. Hence $\operatorname{rank}E(K_n)=4$ and $\Sha(E/K_n)[13^\infty]=0$. There is no new prime-to-13 torsion: good reduction at the totally ramified prime over 13 restricts it to primes 2 and 5, and the corresponding division fields have degrees dividing 6 and 480, prime to the tower degrees. The base torsion is trivial. Together with the rank equality this also gives $E(K_n)=E(\mathbb Q)$, since the Galois action is trivial on its rational span and the group is torsion-free.

For a nontrivial finite wild character $\chi$ of order $13^n$, $U(\chi(\gamma)-1)$ is a unit. The ordinary value is therefore nonzero and has valuation $4/\varphi(13^n)$. Interpolation gives the same valuation for the Gauss-weighted normalized complex central value in the corresponding algebraic embedding, since the ordinary root factors are units. In particular every nontrivial character of every pure wild layer has nonzero complex central value. Artin factorization gives $\operatorname{ord}_{s=1}L(E/K_n,s)=\operatorname{ord}_{s=1}L(E/\mathbb Q,s)$ at every such layer. This isolates the outstanding complex second derivative at the base.

## Independent check at 11

The same directed certificate at $M=11^2=121$, using coefficients through 165000, gives projected masses in half-period units
$$
(4,-4,0,-4,-4,-4,-4,0,-4,4,16)
$$
and exact Taylor coefficients in degrees 0 through 4
$$
(0,88,616,1892,3500)\equiv(0,0,0,0,2)\pmod{11}.
$$
The largest normalized interval width is approximately $0.00207325$. Good reduction gives $|E(\mathbb F_{11})|=18$ and $a_{11}=-6$, so the ordinary root is $5$ modulo 11. The finite inclusion, stabilization, and order argument above also apply at 11, yielding $L_{11}(E,T)=T^4U_{11}(T)$ with $U_{11}$ a unit. Lean checks the eleven projected masses' Taylor coefficients and the finite-field count.

Applying the same Kato and Greenberg argument at 11 gives no new rank and $\Sha(E/K)[11^\infty]=0$ in each pure cyclotomic $\mathbb Z_{11}$ layer. After reduction at 11 the only possible prime-to-11 torsion primes are 2 and 3. Their division-field degrees divide 6 and 48 respectively, so the pure 11-extension adds no torsion either. Hence the point group stays $E(\mathbb Q)$. The pure 11-power nontrivial twists also all have nonzero central values. These two independent towers retain the same untwisted complex order, and the conclusions apply to the pure towers separately.
