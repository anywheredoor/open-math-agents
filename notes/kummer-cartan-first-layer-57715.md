# The eleven Cartan companions of \(E_{57715}\)

Let \(E=E_{57715}:y^2=x^3-57715^2x\), \(K=\mathbb Q(i)\), and \(\psi\) its Hecke character of infinity type \((1,0)\). At \(p=11\), write \(C_n=(\mathbb Z[i]/11^n)^\times\) and \(B_n=(\mathbb Z/11^n)^\times\). In the [Kummer centralizer decomposition](kummer-centralizer-rank-projection.md), the abelian sector \(A_n^+\) has \(L\)-function

\[
L(E/A_n^+,s)=\prod_{\eta\in\widehat{C_n/B_n}} L_K(\psi\eta,s).
\]

This follows by restricting its permutation character to \(G_K\), where it is the regular character of \(C_n/B_n\), and using CM induction. The factor for \(\eta=1\) is \(L(E/\mathbb Q,s)\). The calculation determines the sign of every factor at every level and proves that both ranks increase by exactly seven from \(\mathbb Q\) to \(A_1^+\).

## The signs

Represent an ideal prime to \(2d\cdot11\) by a primary Gaussian generator \(u\), so \(\psi((u))=u\,(N(u)/d)\) with \(d=57715\). The projective CM torsion action kills rational units, hence \(\eta((u))=\eta([u\bmod 11^n])\). It is the same projective action for the untwisted curve \(E_1\). In particular the character \(\eta\) is unramified outside 2 and 11, and \(\eta^c=\eta^{-1}\), since \(u\bar u\) is rational. Let \(\varphi\) be the unitary normalization of \(\psi\) and \(\lambda=1+i\). With the convention that an unramified local character on the uniformizer supplies the ideal's Euler value, the two local components of \(\eta\) satisfy

\[
\eta_{11}(u)=\eta([u])^{-1}\quad(u\in\mathcal O_{K_{11}}^\times),\qquad
\eta_{11}(11)=1,\qquad
\eta_2(\lambda)=\eta([\lambda]).
\]

The first identity follows by testing a global Gaussian generator prime to 2 and 11 and canceling its finite primary unit at 2. The other two follow from the principal ideles \(11,\lambda\), respectively. Explicitly, if \(e(u)u\) is primary with \(e(u)\in\mu_4\), the unit restriction at 2 is \(\eta_2(u)=\eta([e(u)])^{-1}\). It takes the value one on rational odd units.

Put \(a=a(\eta_{11})\), the local conductor exponent, and let \(j\) be determined by \(\eta([\lambda])=i^j\). The sign is

\[
W(\psi\eta)=(-1)^a
  \begin{cases}
  +1,&j\equiv0,1\pmod4,\\
  -1,&j\equiv2,3\pmod4.
  \end{cases}
\tag{1}
\]

Here is the local computation. At 11, \(K_{11}/\mathbb Q_{11}\) is unramified quadratic, \(\eta_{11}\) is trivial on \(\mathbb Q_{11}^\times\), and \(\varphi_{11}(11)=-1\) since the primary generator of \((11)\) is \(-11\). With the trace additive character, Fröhlich–Queyrut gives \(w(\eta_{11})=\eta_{11}(i)\). Unramified twisting then gives the relative factor \((-1)^a\eta([i])\). Write \(\eta([i])=(-1)^\delta\), since \([\lambda]^2=[i]\). [Fröhlich–Queyrut with the trace additive character](https://www.math.iitb.ac.in/~dprasad/lift.pdf#page=4)

At 2, the unit character of \(\varphi_2\) is \(e(u)^{-1}\), of conductor exponent three. For this curve the local quadratic twist from \(E_1\) is unramified and leaves that restriction unchanged. Thus the units of \(\varphi_2\eta_2\) agree with those of \(\varphi_2\) for \(\delta=0\), and with those of \(\varphi_2^{-1}\) for \(\delta=1\). Both have conductor exponent three. The trace additive character has conductor parameter \(2\), the exponent of the different. Since \(\varphi_2^c=\varphi_2^{-1}\) and conjugation preserves the additive character, \(w(\varphi_2^{-1})=w(\varphi_2)\). Also \(\varphi_2(i)=i\) and \(\bar\lambda=-i\lambda\) give \(\varphi_2(\lambda)^2=i\). Consequently the relative factor at 2 is \((i^\delta\eta([\lambda]))^{3+2}=i^\delta\eta([\lambda])\). At the odd primes of \(d\), the local relative factors cancel in pairs at split primes, while at an inert prime \(\eta\) is unramified and trivial on the rational uniformizer. Other places contribute no change. Multiplying by the original sign \(+1\) gives (1). [Local CM character for the conductor-32 model](https://arxiv.org/pdf/1112.4889#page=7) · [Relative root numbers and unramified twisting](https://borowiecki.dev/pdf/2502.12648#page=9)

The group \(C_n/B_n\) is the product of a cyclic tame group of order 12 and a cyclic wild group of order \(11^{n-1}\). The tame assertion follows from the residue norm quotient, and on principal units the \(11\)-adic logarithm identifies the quotient with the anti-invariant rank-one \(\mathbb Z_{11}\)-line modulo \(11^n\). Every nontrivial tame-only character has \(a=1\). A character whose wild part has exact order \(11^{a-1}\) has conductor exponent \(a\), since the reduction maps in this quotient are the local principal-unit filtration. For \(a=1\) there are five minus signs and six plus signs among the eleven nontrivial characters. For \(a\ge2\) there are exactly \(6\varphi(11^{a-1})\) of either sign. The nonvanishing theorem of Rohrlich–Jia over \(K\) therefore gives *exact* increments of \(6\varphi(11^{a-1})\) in analytic rank for all sufficiently high abelian layers. Galois conjugates fixing \(K\) preserve \(\eta([\lambda])\) and hence preserve the sign. The corresponding weight-two simple modular factors have the same Mordell–Weil rank increments by the rank-zero and rank-one theorem for modular abelian varieties. [Rohrlich–Jia, Theorem 1](https://arxiv.org/html/2412.05867v1#S1) · [Arithmetic comparison for modular factors in anticyclotomic towers](https://doi.org/10.1016/j.jnt.2026.06.001)

## The exact calculation at the first level

Use \(g=[1+7i]\) as generator at \(n=1\); it has order 12 and \(g^3=[1+i]\). Define \(\eta_t(g)=\exp(2\pi i t/12)\) for \(t=0,\ldots,11\). Each nontrivial companion has the same conductor \(32(11d)^2\) over \(\mathbb Q\), from the Hecke conductor \((1+i)^3(d)(11)\) and the discriminant \(-4\) of \(K\). The quadratic factor \(t=6\) is \(L(E_{634865},s)\): its Cartan character is the Legendre symbol of the norm modulo 11, hence its rational twist is by \(-11\), and the twist by \(-1\) of \(E_d\) is isomorphic to \(E_d\). Exact Tunnell counts for \(634865=11d\) are \(1408,2816\), proving central value zero. [Tunnell's formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf)

The following are outward enclosures of the indicated first potentially nonzero derivatives. The two central vanishings used for \(t=6\) are exact, by the Tunnell count and positive sign. The other exact central zeros follow from their negative signs.

| \(t\) | Derivative order | Enclosure |
|---:|---:|---:|
| 1 | 1 | \([36.6286,36.6292]\) |
| 2 | 0 | \([2.9711,2.9717]\) |
| 3 | 0 | \([2.1694,2.1700]\) |
| 4 | 1 | \([11.0293,11.0299]\) |
| 5 | 1 | \([34.3011,34.3017]\) |
| 6 | 2 | \([412.5994,412.6000]\) |
| 7 | 0 | \([0.1496,0.1502]\) |
| 8 | 1 | \([14.7055,14.7061]\) |
| 9 | 1 | \([16.9314,16.9320]\) |
| 10 | 0 | \([0.2773,0.2779]\) |
| 11 | 0 | \([5.1033,5.1039]\) |

In particular the abelian-sector comparison now has an exact analytic offset

\[
r_{\rm an}(E/A_1^+)=r_{\rm an}(E/\mathbb Q)+7.
\tag{2}
\]

The coefficient fields at the first level are contained in \(\mathbb Q(\sqrt3)\). The nontrivial Galois action, when present, sends \(t\) to \(5t\bmod12\), since the extension fixing \(i\) sends \(\zeta_{12}\) to \(\zeta_{12}^5\). These forms are distinct by the uniqueness of CM induction, because their type \((1,0)\) characters are distinct and conjugating the imaginary quadratic field changes that type to \((0,1)\). The Weil restriction of \(E\) from \(A_1^+\) is isogenous over \(\mathbb Q\) to the product of the modular abelian varieties for these orbits, including \(E\) and \(E_{634865}\). For this, their Tate representations agree at the unramified Frobenius elements by the Artin factorization, and semisimplicity and Faltings give the isogeny. Every orbit other than \(0,6\) has analytic order zero or one per eigenform. Gross–Zagier and Kolyvagin–Logachev over \(\mathbb Q\) give the corresponding exact Mordell–Weil contributions, totaling five. Thus

\[
\operatorname{rank}E(A_1^+)=9+\operatorname{rank}E_{634865}(\mathbb Q).
\tag{3}
\]

Monsky's matrix for \(D=634865\), using prime order \(5,7,11,17,97\), has interleaved rows with bit masks \(58,833,25,864,138,452,23,736,27,864\), with the low five bits from the first block of the matrix. Its rank is eight, so the pure \(2\)-Selmer dimension is two. The two rational points below are written as \((Da/b,D^2z/b^2)\), where \(ab(a-b)(a+b)=Dz^2\). The last columns give the square classes of \(x,x+D\).

| \(a\) | \(b\) | \(z\) | \(x\) | \(x+D\) |
|---:|---:|---:|---:|---:|
| 8,886,988 | 616,005 | 26,033,795,658 | \(679\) | \(1309\) |
| 13,852,085 | 2,769,844 | 105,511,316,742 | \(1\) | \(485\) |

The two vectors of square classes are independent modulo the classes \((-1,D)\) and \((D,2D)\) of the rational torsion. Lean checks the point equations, the square classes and their independence, and Monsky's matrix and rank. Thus the quadratic companion has arithmetic rank exactly two and \(\Sha(E_D/\mathbb Q)[2^\infty]=0\). Equations (2) and (3) give

\[
\boxed{\quad
\operatorname{rank}E(A_1^+)=11,\qquad
r_{\rm an}(E/A_1^+) - \operatorname{rank}E(A_1^+)
 =r_{\rm an}(E/\mathbb Q)-4.
\quad}
\]

All nontrivial first-level factors now have exact matching ranks. Also \(\Sha(E/A_1^+)[2^\infty]\) is finite, by the Weil restriction isogeny and the finiteness at 2 of every factor, including the base \(E\). The analytic order of the base factor is still two or four, so the absolute order over \(A_1^+\) is nine or eleven. [Lean certificate](../CongruentCartan57715.lean) · [Monsky convention](https://www.dpmms.cam.ac.uk/~taf1000/papers/rankcongr.pdf#page=8) · [Zhang, Theorem A on rank and Tate–Shafarevich finiteness for modular abelian varieties](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/153_1/zhang_s.pdf#page=2)

The [BSD factor calculation over \(A_1^+\)](kummer-cartan-bsd-factors-57715.md) gives the exact local and archimedean terms, the regulator comparison, and integral projectors for the companion factors.
The [quadratic subfield calculation](congruent-quadratic-11-bsd-57715.md) gives the exact integral regulator index and the triviality of \(\Sha(E/\mathbb Q(\sqrt{11}))[2^\infty]\).

## Error bounds for the derivative enclosures

Set \(\alpha=\pi/(2\sqrt2\,11d)\), and define \(V_0(x)=e^{-x}\), \(V_1(x)=\int_x^\infty V_0(y)\,dy/y\), and \(V_2(x)=\int_x^\infty V_1(y)\,dy/y\). The split Mellin integral and integration by parts give \(2\sum a_n V_k(\alpha n)/n\) for the central value at positive sign (\(k=0\)) or the first derivative at negative sign (\(k=1\)). They give \(4\sum a_n V_2(\alpha n)/n\) for the second derivative at positive sign when the central value is zero. The gamma normalization introduces no terms in the derivative once all lower derivatives vanish. The formulas follow directly by integrating \(\log^k t\) against \(e^{-\alpha n t}\) from \(1\) to \(\infty\). [Cremona's exponential integral formulas](https://johncremona.github.io/book/fulltext/chapter2.pdf#page=38)

The sum is over primary Gaussian generators, with the congruent twist weight \((N(u)/d)\) and the phase label of \([u]\) modulo 11. The real and imaginary contributions from \(a+bi\) and \(a-bi\) combine as \(2(a\cos\theta-b\sin\theta)\) times the rational twist and primary sign, for \(a>0\) odd and \(b>0\) even. The real-axis case has multiplicity one. The replay uses exact signed integer sums at scale \(2^{46}\), grouped by the 12 phase labels. Only the final projection uses the cosine and sine table, whose entries are \(0,\pm1,\pm1/2,\pm\sqrt3/2\).

For \(n\le16{,}000{,}000\), dyadic subdivisions use anchor \(n_0\) and relative difference \(0\le\delta=(n-n_0)/n_0<1/256\). The table contains the first four Taylor coefficients in \(\delta\) of the three functions \(V_k(\alpha n_0(1+\delta))\). They are evaluated at the anchor by the convergent series

\[
V_1(x)=-\gamma-\log x-\sum_{\ell\ge1}\frac{(-x)^\ell}{\ell!\ell},
\qquad
V_2(x)=\frac{(\log x+\gamma)^2}{2}+\frac{\pi^2}{12}
       +\sum_{\ell\ge1}\frac{(-x)^\ell}{\ell!\ell^2}.
\]

Here \(x<28\), and the first omitted term beyond \(\ell=144\) is below \(10^{-35}\). The Euler constant is evaluated from the harmonic number at 64 through the \(B_{14}\) term of Euler–Maclaurin with error at most \(|B_{16}|/(16\cdot64^{16})<10^{-28}\). Machin's alternating arctangent series with 40 terms for each of the two arctangents gives error below \(10^{-55}\) in \(\pi\). The 90-digit decimal arithmetic gives table coefficients within \(2\cdot2^{-46}\) of their exact values after rounding. This has ample margin even for the intermediate series sizes below \(e^{28}<2\cdot10^{12}\).

For the cubic remainders, each \(V_k(x(1+\delta))\) is completely monotone in \(\delta\) by its integral formula, so the maximum fourth derivative on \(\delta\ge0\) is its value at zero. The fourth Taylor coefficient in absolute value is at most \(1\) for \(V_0,V_1\). For \(V_2\) it is at most \((15+1+1+1)/4<5\), using \(V_1(x)<15\) at every anchor and \(e^{-x}x^j/j!\le1\). This coefficient can also be read off by expanding \(-V_1(x(1+\delta))/(1+\delta)\) to degree three. The derivative in \(\delta\) is bounded by \(20\) for all three cubics on this range, so truncating \(\delta\) at \(2^{-36}\) and evaluating the fixed-point Horner program makes the total kernel error less than \(1.5\cdot10^{-9}\) per node. The sum of absolute Gaussian weights \(1/|u|\) is bounded by \(8\cdot4000\), using the square shells \(\max(|a|,|b|)=j\) with \(8j\) lattice points. After the derivative factor at most four, the kernel error is at most \(0.000192\). The final integer division in each real and imaginary summand contributes below \(8(8001)^2/2^{46}<0.000008\). Finally \(|a_n/n|\le2\) by the divisor bound and \(\alpha>0.000001749\). The omitted tail is below \(8\cdot600000e^{-27}<0.000010\), using \(V_k(x)\le e^{-x}\) for \(x\ge1\) and \(k\le2\). The uniform enclosure radius \(1/4000\) covers these terms and the final decimal projection. [Single-threaded replay](../congruent_cartan_57715.py) · [Exact integer summation](../congruent_cartan_57715.c)
