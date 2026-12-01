# Four anticyclotomic height tests on the rational Mordell–Weil lattice

Let \(E:y^2=x^3-57715^2x\), \(p=13\), and \(L=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}\). Use the four discriminants \(-2135455,-11543,-24735,-4825799\). For each, take the anticyclotomic \(\mathbb Z_p\)-extension of the imaginary quadratic field \(F_i\), and denote its degree-\(p^r\) layer by \(F_{i,r}\). Define
\[
N_{i,r}=L\cap\operatorname{Tr}_{F_{i,r}/F_i}\bigl(E(F_{i,r})/E(F_{i,r})_{\rm tors}\bigr),
\]
using the image of \(L\) in the torsion-free quotient over \(F_i\). Then the calculation gives
\[
\bigcap_{i=1}^{4}N_{i,r}=p^rL\qquad(r\ge0).
\]
In particular, a rational point that is a trace modulo torsion from every layer in each of these four towers is torsion. The finite descent works with the first heights in all four fields and uses the full tower structure only to interpret the previously determined trace lattice for \(F_1\). [Exact height replay](../heegner_trace_intersection_57715.py) · [Single-tower trace lattice](congruent-heegner-base-norm-torus-57715.md)

## The four cross-height functionals

The quadratic twists of \(E\) by the first three discriminants are respectively \(E_{37},E_5,E_{21}\), where \(E_c:y^2=x^3-c^2x\). For each \(c\), the twist parameter before rescaling is \(c(57715/\gcd(57715,c))^2\). The points used on \(E_c\) are
\[
\left(-\frac{1764}{21025},-\frac{32672766}{3048625}\right),\qquad
\left(\frac{25}{4},\frac{75}{8}\right),\qquad (28,98).
\]
The fourth point is the earlier point \((1032045374140,1009549365097183350)\) on the twist with parameter \(278520989285\). Let \(Q_i\in E(F_i)\) be their transports to the minus eigenspaces. The replay verifies the curve equations after rescaling. [Coordinates for the \(37\)-twist](https://www.asahi-net.or.jp/~kc2h-msm/ec/eca1/cong0.htm) · [Fourth companion and its transport](congruent-heegner-companion-57715.md#the-field-and-its-rank-one-companion)

The discriminants are fundamental, and the class numbers \(656,100,96,3560\) are prime to 13. The class numbers are obtained by exact enumeration of reduced primitive binary quadratic forms. Use roots \(4,1,2,3\) of the four discriminants modulo 13 to orient the respective anticyclotomic characters. Normalize the height as in the earlier computation, dividing the local unit logarithm by \(\log_{13}(1+13)\). Because the class numbers are prime to 13 and 13 splits, the principal units at either 13-adic place surject onto the anticyclotomic \(\mathbb Z_{13}\)-quotient. The heights computed with this convention therefore differ from the primitive Artin normalization by units. A change of the normalization in a field rescales its entire row by a unit. [Explicit anticyclotomic heights](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Computation-of-p-Adic-Heights-and-Log-Convergence.pdf#page=10)

In the saturated rational basis \(P_1,\ldots,P_4\), the matrix of rows \(\bigl(h_{{\rm ac},F_i}(P_j,Q_i)\bigr)_j\) is
\[
\begin{pmatrix}
142&33&47&4\\
39&57&63&106\\
65&151&5&154\\
28&164&78&16
\end{pmatrix}\pmod {169}.
\]
The exact replay uses the formal parameter ratio and the principalized denominator ideal of \([20](P_j+Q_i)\). It checks the opposite height by replacing \(Q_i\) with \(-Q_i\). At 13 the reduction group has order 20 with full rational 2-torsion, and 20 also clears the component groups at the bad primes. The determinant is \(58\bmod 169\), so the four linear functionals give an isomorphism \(L\otimes\mathbb Z_{13}\to\mathbb Z_{13}^4\). Lean verifies the determinant residue modulo 13. [Denominator and formal parameter calculation](congruent-heegner-cross-heights-57715.md#evaluating-the-denominator-contribution-without-factoring-it) · [Lean determinant](../CongruentHeights57715.lean)

## From a trace to a congruence on the base

Fix one field \(F=F_i\) and let \(\rho_F\) be its primitive anticyclotomic Artin character with values in \(\mathbb Z_{13}\). Use \(\rho_{F_r}=\rho_F\circ N_{F_r/F}\) on the idèle classes of \(F_r\). Global reciprocity puts its image in \(p^r\mathbb Z_p\), since these norms have trivial Artin symbol in \(\operatorname{Gal}(F_r/F)\). Thus the height over \(F_r\) for this pulled-back character takes values in \(p^r\mathbb Z_p\). To see this directly, multiply a point by a prime-to-\(p\) integer to put it in the formal group at the places above \(p\) and in the connected components elsewhere. The residue fields above \(p\) are unchanged by the totally ramified tower, and at the bad primes the integral \(j\)-invariant gives potentially good reduction, so the component group orders are prime to 13. The explicit height is then a sum of evaluations of \(\rho_{F_r}\) on the local sigma values and the denominators. Dividing by the square of the multiplier and polarizing preserve divisibility by \(p^r\). [Local formula for a general idèle class character, §2.7](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Computation-of-p-Adic-Heights-and-Log-Convergence.pdf#page=10)

For \(A,B\in E(F)\), the height after restriction to \(F_r\) with this character is \(p^r h_{{\rm ac},F}(A,B)\). This follows from the same formula, by applying the norm to each local entry and summing local degrees. Above 13 the curve is good and the canonical ordinary sigma function commutes with scalar extension. Away from 13 the extension is unramified, so minimal models and the local denominators of restricted points are preserved. By bilinearity and Galois invariance, for \(P\in E(F_r)\) and \(Q\in E(F)\) one has
\[
p^r h_{{\rm ac},F}(\operatorname{Tr}_{F_r/F}P,Q)
=\sum_{g\in\operatorname{Gal}(F_r/F)}h_{\rho_{F_r}}(gP,Q)
=p^r h_{\rho_{F_r}}(P,Q).
\]
Canceling \(p^r\) gives divisibility of the base height by \(p^r\). The height is unchanged by torsion, so the conclusion holds for the trace of a class modulo torsion.

Consequently a vector in \(\bigcap_i N_{i,r}\) maps into \((p^r\mathbb Z_p)^4\) under the matrix above. Invertibility forces every rational lattice coordinate to be divisible by \(p^r\). Conversely the trace of restriction multiplies a rational point by \(p^r\) in every tower. This proves the formula for all \(r\). In the real torus of the rational height lattice the subgroups \(p^{-r}N_{i,r}/L\) have trivial intersection, as do their increasing unions. Their closures may intersect, since taking closure need not preserve this finite-layer intersection.

The two smaller companion parameters, 5 and 21, also provide independent fields for a future test of the cubic Heegner class. The quadratic characters from \(F_i(\sqrt c)/F_i\) there have tame ring-class conductors 5 and 7 respectively. At the shared prime of the two rational twist discriminants, the quadratic extension of \(F_i\) is tamely ramified, and the local character on residue units is pulled back from the rational residue norm and is trivial on the rational units. At the other odd primes the relative character is unramified. The order class numbers at the tame conductors are 600 and 768, so the first 13-layer CM sums would have 93600 and 119808 terms. Those sums are separate from the height replay. The intersection result concerns traces and first \(p\)-adic heights. The complex vanishing \(L''(E,1)=0\) is still open in this calculation.
