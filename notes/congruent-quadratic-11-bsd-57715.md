# The quadratic Cartan subfield for \(E_{57715}\)

Let \(E=E_{57715}:y^2=x^3-57715^2x\), \(L=\mathbb Q(\sqrt{11})\), \(D=634865=11\cdot57715\), and \(E'=E_D\). This is the quadratic subfield of the first real Cartan field. The known point computations and Monsky matrices give ranks four and two for \(E(\mathbb Q)\) and \(E'(\mathbb Q)\), and both rational \(2\)-primary Tate–Shafarevich groups are trivial. The quadratic twist \(E'\) has complex order two by an exact central vanishing and a nonzero second-derivative enclosure. [Base descent](congruent-rank-four-57715.md) · [Companion descent and analytic calculation](kummer-cartan-first-layer-57715.md)

The exact index of the points from the two rational factors in \(E(L)\) is four. The Tamagawa product over \(L\) is \(2^{15}\), and \(\Sha(E/L)[2^\infty]=0\).

## The index from point division over \(L\)

Write \(\sigma\) for the nontrivial automorphism, \(A=E(\mathbb Q)\), and \(B=\iota E'(\mathbb Q)\), where
\[
\iota(x',y')=(x'/11,y'/(11\sqrt{11})).
\]
These are the invariant and anti-invariant point groups. Their intersection is \(T=E[2]\), and \(H=A+B\) contains \(2E(L)\), since \(2P=(P+\sigma P)+(P-\sigma P)\).

The full torsion group over \(L\) is \(T\). At 3 the residue field is \(\mathbb F_9\) and the reduced curve has 16 points. At 19 the residue field is \(\mathbb F_{19}\) and the curve has 20 points. Both rational Frobenius traces are zero, since the two primes are inert in \(\mathbb Q(i)\) and are good. Prime-to-residue-characteristic reduction at these two places gives the bound of four. The same rational primes give reduced orders 4 and 20 for \(E'\) over \(\mathbb Q\), so its rational torsion is also of order four.

Multiplication by 2 identifies \(E(L)/H\) with the kernel of \(H/2H\longrightarrow E(L)/2E(L)\), using \(E(L)[2]\subset H\). The four points \(P_1,\ldots,P_4\) of the base descent, two points \(Q_1,Q_2\) of the companion descent transported by \(\iota\), and the torsion points \((0,0),(57715,0)\) give an ordered basis of \(H/2H\). For each rational factor the selected points form a basis modulo 2 and torsion by its Kummer calculation. Modulo 2, adjoining the two sets of free classes and one copy of \(T\) then gives the stated basis of \(H/2H\).

Use the full rational \(2\)-torsion Kummer map with coordinates \((x,x+57715)\) and the usual specializations at torsion. The coordinate classes of the transported twist points are represented by the original rational pairs for \(E'\), since division by 11 does not change the square classes in \(L\). A rational number becomes a square in \(L\) exactly when its rational square class is \(1\) or \(11\). Thus the sign and primes \(2,5,7,17,97\) give independent binary coordinates for the classes that occur here. List the first coordinate in the low six bits and the second in the high six.

| Point | Rational representatives | Binary row encoded as an integer |
| --- | --- | ---: |
| \(P_1\) | \((-1,119)\) | 1537 |
| \(P_2\) | \((-85,70)\) | 917 |
| \(P_3\) | \((-1,35)\) | 769 |
| \(P_4\) | \((35,238)\) | 1676 |
| \(Q_1\) | \((679,1309)\) | 1576 |
| \(Q_2\) | \((1,485)\) | 2304 |
| \((0,0)\) | \((-1,57715)\) | 3841 |
| \((57715,0)\) | \((57715,115430)\) | 4028 |

The complete list of row combinations with sum zero has masks \(0,97,182,215\). The kernel has rank two, and \(I=[E(L):H]=4\). In particular \(E(L)\) is generated over \(H\) by two half-points with doubles
\[
P_1+Q_2+(0,0),\qquad
P_2+P_3+Q_1+Q_2+(57715,0).
\]
The two generating masks \(97,182\) project to \(\overline P_1,\overline P_2+\overline P_3\) on the base free lattice and \(\overline Q_2,\overline Q_1+\overline Q_2\) on the twist lattice. If \(2P=a+b\) with \(a\in A,\ b\in B\), then \(P+\sigma P\) and \(a\) have the same free class, and \(P-\sigma P\) and \(b\) have the same free class. Both norm images contain twice their target free lattices. Consequently the ordinary norm image modulo torsion has index four in the base free lattice, and the twisted norm surjects onto the twist free lattice. The joint norm image on the two free lattices has index \(2^6/I=16\). [Lean checks of the binary rows and full kernel](../CongruentCartan57715.lean)

## The dyadic component group

At 2 the field \(L\) is totally ramified with residue field \(\mathbb F_2\). The discriminant of \(L\) is \(44\), and \(\pi=3+\sqrt{11}\) has norm \(-2\) and satisfies \(\pi^2-6\pi-2=0\). Normalize the local valuation by \(v(\pi)=1\), so \(v(2)=2\). The curve \(E\) is the unramified quadratic twist of \(E_1:y^2=x^3-x\) there. Indeed \(-57715\equiv5\bmod 8\) defines the unramified quadratic extension of \(\mathbb Q_2\), which remains unramified quadratic over the totally ramified completion of \(L\), and \(E_{-57715}=E_{57715}\).

For \(E_1\), write \(x=1+X,\ y=Y+X\). The equation becomes
\[
Y^2+2XY=X^3+2X^2+2X.
\]
In Tate's algorithm the cubic of Step 6 reduces to \(T^3+T=T(T+1)^2\). The earlier exits do not apply since \(a_6=b_6=0\), \(v(b_2)=4\) and \(v(b_8)=4\). Translate \(X=X'+\pi\) to move the repeated direction to zero. The coefficients now are
\[
\begin{aligned}
a_1&=2, & a_2&=3\pi+2, & a_3&=2\pi,\\
a_4&=3\pi^2+4\pi+2=2\pi(2\pi-1), &&
a_6=\pi^3+2\pi^2+2\pi=2\pi^2(\pi-2).
\end{aligned}
\]
The first quadratic in Step 7 reduces to \(Y^2\) since \(v(a_3)=3\) and \(v(a_6)=5\). In the next quadratic, \(a_2/\pi,\ a_4/\pi^3,\ a_6/\pi^5\) are all units, giving \(X'^2+X'+1\) over \(\mathbb F_2\). This gives type \(I_2^*\) and Tamagawa number two. The algorithm terminates without rescaling the differential, so the original equation is minimal. The unramified twist has the same minimal discriminant valuation, and has the same Tamagawa number because negation is trivial on the geometric component group \((\mathbb Z/2)^2\). Thus \(E/L\) has \(c_2=2\) and the original differential is minimal. As a check, the conductor exponent over \(L\) is \(12-4-2=6\), which also gives the sum \(2v_2(44)+6=10\) of the two rational dyadic conductor exponents. [Tate's algorithm, Step 7](https://wstein.org/Tables/antwerp/tate/tate.pdf#page=18) · [Lean checks of translations and residue polynomials](../CongruentCartan57715.lean)

At the odd bad primes, \(5,7,97\) split in \(L\) and \(17\) is inert. At all seven places the type is \(I_0^*\) and the Tamagawa number is four. The full rational 2-torsion injects into the component group at an additive prime of odd residue characteristic. The original equation remains minimal at these places, and is good at 11. Over \(\mathbb Q\), the rational curves have Tamagawa number two at 2: \(E'\) is locally \(E_1\) since \(634865\equiv1\bmod8\), and \(E\) is its unramified twist. For \(E_1\) the translated equation above has \(v_2(b_8)=2\) and gives type III with Tamagawa number two. The rational odd bad primes each have type \(I_0^*\) with Tamagawa number four. All original rational differentials are minimal since every discriminant valuation at a bad prime is six.

## The regulator and Tate–Shafarevich group

Write \(\mathcal D_{M}(C)\) for the BSD period and Tamagawa term divided by \(|C(M)_{\rm tors}|^2\), including the field discriminant factor \(|\operatorname{disc}M|^{-1/2}\), and let \(\Omega_E\) be the total real period. The real period of \(E'\) is \(\Omega_E/\sqrt{11}\) by pullback of its differential along \(\iota\). Both real places of \(L\) contribute the same period. Thus
\[
\mathcal D_L(E)=2^{10}\Omega_E^2/\sqrt{11},\qquad
\mathcal D_{\mathbb Q}(E)=2^5\Omega_E,\qquad
\mathcal D_{\mathbb Q}(E')=2^7\Omega_E/\sqrt{11}.
\]
The ratio of the first term to the product of the other two is \(1/4\). In the number-field BSD height convention, each rational-factor height pairing scales by two over \(L\). The invariant and anti-invariant spaces are orthogonal because \(\sigma\) preserves the pairing. The rank is six, and the square of the index \(I\) relates the subgroup determinant to the full determinant. Therefore
\[
\frac{\operatorname{Reg}(E/L)}
{\operatorname{Reg}(E/\mathbb Q)\operatorname{Reg}(E'/\mathbb Q)}
=\frac{2^6}{I^2}=4.
\]

The addition isogeny \(E\times E'\to\operatorname{Res}_{L/\mathbb Q}E\) has kernel the common rational \(2\)-torsion, with degree four. Its polarized dual consists of the two norm maps. Shapiro identifies the Tate–Shafarevich group of the Weil restriction with \(\Sha(E/L)\). Since both rational primary groups vanish, the \(2\)-primary group over \(L\) is finite: the isogenies in the two directions compose to multiplication by two, and the subgroup killed by two is finite by finiteness of the \(2\)-Selmer group. The Cassels–Tate isogeny formula applies with only the \(2\)-primary groups, since the degree of the isogeny is a power of two. The regulator and period/Tamagawa ratios cancel, so
\[
\boxed{\Sha(E/\mathbb Q(\sqrt{11}))[2^\infty]=0.}
\]
This conclusion uses the arithmetic isogeny formula independently of the conjectural complex leading-term formula. [Cassels–Tate isogeny formula with primary groups, Dokchitser–Dokchitser, Theorem 4.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=19) · [Weil restriction and discriminant normalization, §§2–3](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=6)

Artin factorization also gives \(r_{\rm an}(E/L)=r_{\rm an}(E/\mathbb Q)+2\) and \(L^*(E/L,1)/L^*(E/\mathbb Q,1)=L''(E',1)/2\), with each star taken at the actual order. The difference \(r_{\rm an}-r_{\rm alg}\) is therefore identical over \(L\) and \(\mathbb Q\). Factoring out the quadratic companion cancels the unknown rational leading coefficient, so these relative calculations are consistent with both analytic orders still possible over \(\mathbb Q\). The central equality required for weak BSD for \(E\) is \(L''(E,1)=0\).
