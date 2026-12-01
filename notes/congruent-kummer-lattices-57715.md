# Arithmetic of the prime-sector fields for \(E_{57715}\)

Let \(E:y^2=x^3-d^2x\), \(d=57715\), and set \(J=\mathbf Q(\sqrt{1649})\), \(F=J(\sqrt{70})\), and \(K=F(i)\). The rational rank is four. The three nontrivial twists in \(F\) have analytic rank zero, so the rank over \(F\) is four and the rank over \(K\) is eight. Here the arithmetic rank uses the exact rank-zero theorem for those companions and the CM self-twist by \(-1\). The prime-sector construction gives the same complex analytic order over \(F\) as over \(\mathbf Q\) and twice that order over \(K\). [Base rank](congruent-rank-four-57715.md#exact-mordellweil-rank) · [Prime-sector fields and central values](congruent-kummer-prime-sectors-57715.md)

The Mordell–Weil enlargement from \(\sqrt{1649}\) has index four over both \(\mathbf Q\) and \(\mathbf Q(i)\). Adjoining \(\sqrt{70}\) gives no further points in either tower. With number-field BSD height normalization, the regulators over \(F\) and \(K\) are \(16 R\) and \(4096 R^2\), where \(R=\operatorname{Reg}(E/\mathbf Q)\). The \(2\)-primary Tate–Shafarevich groups over \(F\) and \(K\) have orders \(256\) and \(65536\), respectively.

## Point indices from halving

The primes \(37,53\) split completely in \(K\). The square roots of \(1649,70,-1\) modulo the two primes can be taken to be \((13,12,6)\) and \((18,21,23)\). The reduction orders of \(E\) are \(36,68\). Reduction on prime-to-characteristic torsion at the two primes leaves exactly \(T=E[2]\) as the full torsion subgroup over \(K\) and all its subfields. [Lean point counts and splitting](../CongruentKummerLattices.lean)

Because the ranks over \(\mathbf Q\) and \(F\) agree, each Galois automorphism of \(F/\mathbf Q\) acts trivially on the free part of \(E(F)\). Differences between a point and its conjugates lie in \(T\), so \(2E(F)\subset E(\mathbf Q)\). Doubling identifies \(E(F)/E(\mathbf Q)\) with the kernel of \(E(\mathbf Q)/2E(\mathbf Q)\to E(F)/2E(F)\), since the whole doubling kernel is already rational. The four saturated rational generators \(P_1,\ldots,P_4\) and \(T_0=(0,0),T_d=(d,0)\) give the ordered basis for this test. The Kummer coordinates are \((x,x+d)\), with the usual torsion specializations. A rational class becomes a square in \(F\) exactly when it belongs to \(\{1,1649,70,115430\}\) modulo squares. [Saturation](congruent-height-pencil-57715.md#real-height-and-saturation-at-every-prime) · [Halving criterion](https://people.math.ethz.ch/~halorenz/publications/pdf/div2.pdf)

The subset masks that clear both coordinates are \(0,20,45,57\) with bits numbered from zero. The two generator masks \(20,57\) correspond to \(P_3+T_0\) and \(P_1+P_4+T_0+T_d\), whose coordinate classes are \((1,1649)\) and \((1649,1)\). Both doubles can already be halved over \(J\). This proves \([E(F):E(\mathbf Q)]=4\) and \(E(F)=E(J)\).

Now put \(M=\mathbf Q(i)\) and \(B=E(\mathbf Q)+[i]E(\mathbf Q)\). For any \(Q\in E(M)\), the sum with its conjugate is rational and the difference lies in \([i]E(\mathbf Q)\). Thus \(2E(M)\subset B\). The ordered basis of \(B/2B\) uses \(P_1,\ldots,P_4,[i]P_1,\ldots,[i]P_4,T_0,T_d\). Modulo Gaussian squares, \([i]\) sends \((x,x+d)\) to the pair of classes \((x,x(x+d))\), because \(-1\) is a square and \(x(x+d)(x-d)=y^2\). The kernel of \(B/2B\to E(M)/2E(M)\) has dimension four with generator masks \(17,39,68,140\). Each of these masks contains exactly one of the four distinct imaginary free generators and has no torsion entry. If \(H_1,\ldots,H_4\) are halves of the corresponding sums in \(M\), then \(P_1,\ldots,P_4,H_1,\ldots,H_4\) form a free basis over \(M\), and \([E(M):B]=16\).

The ranks over \(M\) and \(K\) agree, so \(2E(K)\subset E(M)\) by the same conjugate-difference argument. For the new basis, the four half-points can be chosen with these Kummer coordinates.

| Point | \(x\) | \(x+d\) |
|:---|:---|:---|
| \(H_1\) | \(11067+56644i\) | \(68782+56644i\) |
| \(H_2\) | \(40230+1035i\) | \(97945+1035i\) |
| \(H_3\) | \(54285+19600i\) | \(112000+19600i\) |
| \(H_4\) | \(51800-5635i/2\) | \(109515-5635i/2\) |

A Gaussian rational class becomes a square in \(K\) exactly when multiplying it by one of \(1,1649,70,115430\) gives a square in \(M\), by the quadratic subfields of \(K/M\). Testing the ten subset bits gives the kernel masks \(0,260,525,777\). The nontrivial coordinate pairs modulo Gaussian squares are \((1,1649),(1649,1649),(1649,1)\) in that order. Thus \([E(K):E(M)]=4\), \(E(K)=E(J(i))\), and \([E(K):B]=64\). [Exact Gaussian replay](../congruent_kummer_lattices_57715.py) · [Lean checks of the rational and first Gaussian kernels](../CongruentKummerLattices.lean)

For heights, base change multiplies every pairing by the degree in the BSD normalization. The rational and \([i]\)-translated free spaces are orthogonal by complex conjugation. Also \([i]\) preserves the pairing. The regulator factors from the indices are

\[
 R_F=\frac{4^4}{4^2}R=16R,\qquad
 R_M=\frac{2^8}{16^2}R^2=R^2,\qquad
 R_K=\frac{8^8}{64^2}R^2=4096R^2.
\]

In particular \(R_K/R_F^2=16\).

## Local invariants at the dyadic places

The radicand \(1649\) is a square in \(\mathbf Q_2\), so \(F\) has two completions equal to \(\mathbf Q_2(\pi)\), \(\pi^2=70\), with residue field \(\mathbf F_2\). The curve \(E\) is the unramified quadratic twist of \(E_1:y^2=x^3-x\) there, since \(-d\equiv5\pmod8\). Begin Tate's algorithm for \(E_1\) with \(x=1+X, y=Y+X\), giving \((a_1,a_2,a_3,a_4,a_6)=(2,2,0,2,0)\). The cubic in Step 6 is \(T^3+T\), with double root one. Make the successive translations \(X\mapsto X+\pi\), \(Y\mapsto Y+\pi^2\), and \(X\mapsto X+\pi^2\). The required coefficients after each stage, written as pairs in the basis \(1,\pi\), are as follows.

| Translation just applied | \(a_2\) | \(a_3\) | \(a_4\) | \(a_6\) |
|:---|:---|:---|:---|:---|
| \(X+\pi\) | \((2,3)\) | \((0,2)\) | \((212,4)\) | \((140,72)\) |
| \(Y+\pi^2\) | \((2,3)\) | \((140,2)\) | \((72,4)\) | \((-4760,-68)\) |
| \(X+\pi^2\) | \((212,3)\) | \((280,2)\) | \((15052,424)\) | \((353080,14912)\) |

The three successive quadratics of Step 7 reduce to \(Y^2+1\), \(X^2+1\), and \(Y^2+Y+1\). The last is separable and irreducible, giving \(I_3^*\), Tamagawa number two, and minimality for the original model of \(E_1\). To compute the twist directly, \(d/3\equiv1\pmod8\) is a square unit in \(\mathbf Q_2\), so \(E\) is isomorphic to \(E_3\) by a unit scaling. The same translations for \(E_3\) preserve the first two reduced quadratics. The last-stage \(a_6=352512+14904\pi\) now has valuation seven, and \(a_3\) still has valuation three, so the third quadratic is \(Y^2+Y\). Thus \(E\) has symbol \(I_3^*\) and Tamagawa number four at each dyadic place of \(F\), with the original invariant differential minimal. [Tate's algorithm, Steps 6 and 7](https://wstein.org/Tables/antwerp/tate/tate.pdf#page=18) · [Lean verification of the coefficient valuations](../CongruentKummerLattices.lean)

Each dyadic completion of \(K\) is \(\mathbf Q_2(i,\sqrt{70})\), totally ramified of degree four. Indeed \(u=\sqrt{70}/(1+i)-1\) satisfies \(u^2+2u+1+35i=0\), Eisenstein over \(\mathbf Q_2(i)\) since \(N_{\mathbf Q_2(i)/\mathbf Q_2}(1+35i)=1226\) has valuation one. After the initial translation for \(E_1\), scale by \(u\) to get the integral model \((C,B,0,A,0)\), where \(A=2/u^4, B=Au^2, C=Au^3\). Since \((u+1)^4=-1225\), one has \(A=-U^{-1}\) for the unit \(U=613+3u^2+2u+2u^3\). Move the singular point and tangent via \(x=1+X, y=Y+X\). The resulting coefficients, multiplied by \(U\), are

\[
 N_1=2U-u^3,\quad N_2=2U-u^2+u^3,\quad N_3=-u^3,\quad
 N_4=1838+7u^2+6u+7u^3,\quad N_6=612+2u+2u^2+2u^3.
\]

Their valuations give the same Step 6 cubic \(T^3+T\). After the translation \(X\mapsto X+u\), the new \(a_2\) has valuation one and the new \(a_3\) valuation three. The new fourth numerator \(N_4+2N_2u+3Uu^2\) is congruent to \(u^3\) modulo \(u^4\). The new sixth numerator \(N_6+N_4u+N_2u^2+Uu^3\) vanishes modulo \(u^6\) since the displayed contributions \(4u,620u^3,6u^4,4u^5\) all have valuation at least six and the remaining terms already vanish. Step 7 gives \(Y^2\) and then \(X^2+X\). The split second quadratic gives \(I_2^*\), Tamagawa number four, and minimality of the scaled model. Replacing \(E_1\) by \(E_3\) in the scaled model changes \(a_4\) by \(-4A\) and \(a_6\) by \(-8/u^6\) of valuations eight and six, respectively. These changes preserve the three reduced polynomials. Relative to the original differential the scale contributes a factor two at each dyadic place of \(K\).

## The isogeny comparison for the strong formula

Write \(\mathcal D_L\) for the total archimedean period times the finite Tamagawa and differential factors, divided by \(|\operatorname{disc}L|^{1/2}|E(L)_{\mathrm{tors}}|^2\). Use the total real period \(\Omega\) for \(E/\mathbf Q\). At each odd \(p\mid d\), the ramification index over \(\mathbf Q\) in both \(F\) and \(K\) is two. The square class of the twist is then a unit at the odd prime, so the reduction is good and one scaling by the local uniformizer makes the original model minimal. The differential factor across primes above \(p\) is \(p^2\) over \(F\) and \(p^4\) over \(K\).

The real quadratic discriminants defining \(F\) are \(1649,280,461720\). Their product gives \(|\operatorname{disc}F|^{1/2}=8d\). Hence \(\mathcal D_F=d\Omega^4/8\). Over \(\mathbf Q\), the real periods of the four twists multiply to \((d/2)\Omega^4\) by scaling the short models. The Tamagawa products for parameters \(d,35,3298,2\) are \(2^9,2^5,2^6,2^2\). For an even parameter \(2m\) with \(m\) odd, the initial Step 6 cubic is \(T^3+T\). After translating \(x\) by two, the two Step 7 quadratics are \(Y^2\) and \(X^2+X\), giving \(c_2=4\) and minimality. For odd parameters the dyadic symbol is III and \(c_2=2\). The good CM-inert primes \(3,19\) give orders \(4,20\) for all four rational curves, so their rational torsion groups have order four. Thus the product of their four rational \(\mathcal D\) terms is \(32d\Omega^4\), and \(\mathcal D_F/\prod_\chi\mathcal D_{\mathbf Q}(E^\chi)=1/256\).

The four other quadratic discriminants defining \(K\) are \(-4,-4\cdot1649,-280,-461720\). Therefore \(|\operatorname{disc}K|^{1/2}=4|\operatorname{disc}F|\). For this square CM lattice, one complex period is \(\Omega^2/2\) with the measure \(2\,dx\,dy\). Four complex places thus give the archimedean ratio \(1/16\) relative to the square of the period over \(F\). The dyadic ratio is \((4\cdot2)^2/4^4=1/4\). The odd finite factors cancel in the ratio. The discriminant and torsion ratios are \(1/4\) and \(16\), respectively. Consequently \(\mathcal D_K/\mathcal D_F^2=1/16\), exactly offsetting the regulator ratio.

Tunnell's exact central-value formula in the total-period convention gives \(L(E_n,1)/\Omega_n=(2A-B)^2/32\) for odd \(n\) and \((2A-B)^2/16\) for even \(n\), with \(A,B\) the two representation counts. For \(35,3298,2\) this gives ratios \(2,64,1/4\). The full rank-zero CM theorem gives Sha orders \(1,16,1\) after inserting the rational Tamagawa products and torsion. The product of the four rational factors is \(2\)-power isogenous to \(\operatorname{Res}_{F/\mathbf Q}E\) by the four quadratic characters. Further, \(\operatorname{Res}_{K/F}E\) is \(2\)-power isogenous to \(E\times E\) over \(F\) by the CM self-twist. These isogenies identify the odd-primary groups and give the isogeny-invariant BSD factors for the \(2\)-primary groups. Finiteness of their \(2\)-primary parts follows from the finite groups on the rational side, including \(\Sha(E/\mathbf Q)[2^\infty]=0\), since the reverse isogenies compose to powers of two and the finite-level Selmer groups are finite. Shapiro identifies the Sha of each restriction with the group over the extension. The relative \(\mathcal D\)-and-regulator ratios are \(1/16\) from the rational product to \(F\), and \(1\) from \(E\times E\) over \(F\) to the restriction from \(K\). It follows unconditionally that

\[
 \boxed{\#\Sha(E/F)[2^\infty]=256,\qquad \#\Sha(E/K)[2^\infty]=65536.}
\]

[Tunnell's central-value formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) · [Burungale–Flach, Corollary 2](https://arxiv.org/pdf/2206.09874#page=4) · [Primary isogeny formula and Weil restriction, Dokchitser–Dokchitser](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=19)

With \(L^*\) taken at the actual analytic order, Artin factorization gives

\[
 \frac{L^*(E/F,1)}{\mathcal D_F R_F}
   =256\,\frac{L^*(E/\mathbf Q,1)}{\mathcal D_{\mathbf Q} R},\qquad
 \frac{L^*(E/K,1)}{\mathcal D_K R_K}
   =\left(\frac{L^*(E/F,1)}{\mathcal D_F R_F}\right)^2.
\]

The extra quadratic field needed to separate the prime sectors leaves the free points unchanged while changing local and Sha factors by explicit amounts. Both identities hold in either analytic-order branch of the original curve. The exact vanishing of \(L''(E,1)\) and the absolute leading-coefficient equality over the rationals remain open.
