# Full first-layer genus trace at 13 and 103

For \(E_d:y^2=x^3-d^2x\), \(d=57715\), use \(F=\mathbb Q(\sqrt{-37d})\), the unramified quadratic genus character \(\chi\) of \(F(\sqrt{-d})/F\), \(p=13\), and the inert detector prime \(\ell=103\). The complete finite sum through binomial degree three has moments
\[
(0,\ 0,\ 0,\ (14,84))
\]
in the 13-torsion of \(E_1\) over \(\mathbb F_{103^2}\), with \((14,84)\in E_1(\mathbb F_{103})\). This gives exact augmentation order three for the ordinary genus-character Heegner class once transferred to \(E_d/F\) by the index argument below. It leaves the complex vanishing \(L''(E_d,1)=0\) open. [Full replay](../heegner_genus_full_trace_57715.py) · [Root-25 checkpoint](heegner-genus-full-root25.json)

## Exact finite sum

Choose the cyclic level-32 subgroup on which \(\omega=(1+\sqrt{D_F})/2\) acts by 25 modulo 32. The weighted moments are
\[
S_j=[8]\sum_{\mathfrak a\in\operatorname{Pic}(\mathcal O_{169})}
\chi(\mathfrak a)\binom{\lambda(\mathfrak a)}{j}\,
\overline{\pi_1(x_{\mathfrak a})},\qquad j=0,1,2,3.
\]
The factor \(8=(103+1)/13\) projects onto the 13-torsion up to a unit. The replay enumerates 41 cosets of the order-16 ramified subgroup. Each gives \(16\cdot 12\cdot 13\) inputs, for 102336 inputs in total. In each coset, it transports both the marked 32-subgroup and the order-169 points through the horizontal path. The three degree-two steps use the opposite CM eigenspace, so the marked 32-subgroup is retained. On every maximal-order target it constructs 12 distinct first kernels and 13 distinct second kernels over each one. The wild label is the local exponent plus the accumulated horizontal offset, reduced to its representative in \(0,\ldots,12\). The ramified subgroup contributes genus signs and zero offset in the wild quotient. The reduced-form cover, signs, and offsets are checked separately. [Class group and weights](congruent-heegner-genus-trace-57715.md)

The computation sums points via a two-coordinate basis of \(E_1[13]\). With basis points \((88,8i)\), \((14,84)\), the four totals are \((0,0),(0,0),(0,0),(0,1)\). The complete table has 41 coset rows. The independent root-8 enumeration reverses the direction at 2 and uses different coset paths. It gives the same four totals. Normalization of the short Weierstrass models allows reuse of residue-field 13-isogenies. The cache recognizes the actual 32-subgroup by its entire chain of four signed roots and the first order-two abscissa. [Root-8 checkpoint](heegner-genus-full-root8.json)

The zeroth moment is expected to vanish exactly. The genus-character Gross–Zagier formula at conductor one gives zero height, since \(L(E_d,1)=0\) and \(L(E_{37},1)=0\). The ordinary trace relations and reduction modulo 13 give the same vanishing in this first-layer sum. Vanishing through degree two also agrees with the cubic lower bound. The first nonzero cubic moment is unchanged by a common translation of the origin of \(\lambda\).

Lean verifies the addition of the 41 exported root-25 coset rows and that the nonzero point \((14,84)\) is killed by 13 in the affine group law over \(\mathbb F_{103}\). The marked CM enumeration and isogeny transports are verified by the exact Python replay for each orientation. [Lean receipt](../HeegnerGenusReceipt57715.lean)

## Transfer to \(E_d\) and exact order

At 103, \(-d\equiv68=45^2\), so the twisting map using 45 carries \((14,84)\) to \((25,55)\) on \(E_d\). Relative to \([8]\overline{P_1}=(29,20)\), this is log 11 modulo 13. The unit root of \(E_1\) at 13 satisfies \(\alpha\equiv6\bmod13\), so the regularization multiplies the cubic moment by \(\alpha^{-2}\equiv4\). The conductor-13 correction is killed by the cubic weights. This proves nonvanishing of the Iwasawa Heegner class \(\kappa_\infty\), since an identically zero class gives zero in every finite layer.

Apply the Heegner Kolyvagin index bound to the twisted and signed norm-compatible points. The ordinary base Selmer space has dimension five, with conjugation dimensions four and one. Its first anticyclotomic Bockstein has rank at most two. The rank-one assertion and the resulting four torsion elementary divisors force torsion characteristic order at least six. The index bound then gives \(e\ge3\) for \(\kappa_\infty\). The cubic group-ring identity and the nonzero finite sum give \(e\le3\). With the above twist and generator normalization the \([8]\)-projected residue of the leading point \(z_0=(\kappa_\infty/V^3)|_{V=0}\) has log \(-4\cdot11=8\bmod13\) at 103. [Genus-branch index bound](congruent-heegner-genus-kolyvagin-57715.md) · [Cubic extraction](congruent-heegner-first-layer-57715.md)

The torsion order is exactly six because it is both at least six and at most \(2e=6\). The four positive elementary exponents are consequently \(1,1,2,2\). The first height has rank exactly two, since rank at most one would make the sum of the four exponents at least seven. Its radical is therefore a three-plane in the plus eigenspace, which contains \(z_0\).

The cubic term is \(p\)-adic. The complex identity in this auxiliary field is \(L^{(3)}(E_1/F,\chi,1)=3L''(E_d,1)L'(E_{37},1)\), with the companion derivative independently certified positive. An argument forcing the left-hand side to vanish is still missing.
