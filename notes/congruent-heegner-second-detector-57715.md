# An independent finite-field reduction of the cubic Heegner class

Let \(E=E_{57715}\), \(p=13\), \(D=-2135455\), and \(F=\mathbb Q(\sqrt D)\). The genus Heegner class is taken on \(E_1:y^2=x^3-x\) using the quadratic character of \(F(\sqrt{-57715})/F\). The ordinary class is divisible by exactly the third power of the anticyclotomic augmentation, and its primitive leading class on \(E\) is \(z_0\). The independent computation at 883 distinguishes \(z_0\) from the cyclotomic Kato direction modulo 13, even after accounting for the sign choices in reduction. [Original cubic receipt](congruent-heegner-genus-full-57715.md) · [Kato comparison and predicted residues](congruent-kato-genus-comparison-57715.md#finite-field-reductions-that-determine-the-full-residue)

## Seed and horizontal paths at 883

At \(l=883\), the curve \(E_1\) is supersingular with squared Frobenius \([-l]\). Let \(i\) denote the square-CM automorphism and \(\pi\) the \(l\)-Frobenius. Then
\[
\xi=864i+33\pi+22i\pi,\qquad
\xi^2=-864^2-883(33^2+22^2)=D.
\]
The endomorphism \(1+\xi\) kills \(E_1[2]\): Frobenius is the identity on the full rational 2-torsion, and the combined coefficient of \(i\) reduces to zero. Thus \((1+\xi)/2\) is an endomorphism and realizes the maximal order of discriminant \(D\). Deuring lifting identifies the resulting oriented seed with a reduction of a maximal-order CM point. The two eigenlines modulo 32 give the two level markings. [CM reductions and optimal embeddings, §4.10](https://webusers.imj-prg.fr/~christophe.cornut/papers/liftings.pdf#page=15)

The ramified ideal subgroup has order 16. In the quotient of order 41, use the class of the chosen 2-ideal as generator. The split ideals over \(79,239,307\) with odd roots \(51,201,61\) have exponents \(33,2,13\). Taking each such ideal once in either direction or omitting it, together with up to three 2-steps, covers all 41 cosets. The class-group code computes the reduced forms, genus signs, and offsets for the fixed local generator \(1+13\sqrt D\). The higher points in the opposite 2-direction are retained in their field of definition until their current kernel has order two. [Class-group paths and offsets](../heegner_genus_class_cover_57715.py)

The same path calculation supports a further detector at \(l=467\). There the seed is \(1461i+\pi+i\pi\). The fields for the split ideals over 43 and 79 have degrees 3 and 78 over \(\mathbb F_{467^2}\). The corresponding exponents in the quotient of order 41 are \(26,33\). Up to six steps at 2 complete the cover, using an order-64 generator for the opposite direction. [Parameterized exact replay](../heegner_genus_full_trace_57715.py)

## Exact field arithmetic and comparison convention

At 883 the implementation uses the primitive element \(\eta=5+i\) of \(\mathbb F_{883^2}^\times\). It checks primitivity against every prime divisor of \(883^2-1\). The binomial extensions for the torsion use \(u^n=\eta\). The Frobenius computation uses \(u^{883^2}=\eta^{\lfloor883^2/n\rfloor}u^{883^2\bmod n}\) and iterates on monomials. This works for the degree-16 extension used for level marking, where the Frobenius also permutes the basis. Polynomial products are computed by exact packed integer convolution, with a slot bound \(4n l^2\) that precludes carries. Base-field square and cube roots are obtained directly, so the larger residue prime needs no table of its entire field. [Extension implementation](../heegner_transport_57715.py) · [Direct base-field square roots](../heegner_level32_57715.py)

Both detector calculations use the same local wild generator. Changing the initial CM lift translates the wild label and changes the genus character by a constant sign. The translation adds only lower binomial moments to the cubic moment. Those moments vanish for the complete sum. Reversing the wild orientation changes the cubic by sign as well, and choosing the other square root in the twisting map negates the point on \(E\). Therefore the comparison between different detector primes uses the unordered values \(\{\rho_l(z_0),-\rho_l(z_0)\}\). Within a fixed choice at 103, \(\rho_{103}(z_0)=8\). At 883 the cyclotomic Kato candidate would give \(\{6,7\}\). The two candidates for simultaneous vanishing of the divided logarithm and normalized cyclotomic self-height give values \(\{3,10\}\) and \(\{2,11\}\). These sets are disjoint. [Reduction and height candidates](congruent-kato-genus-comparison-57715.md#remaining-tests-on-the-heegner-specialization)

## Complete trace and its consequence

The complete level-25 orientation run at 883 covers \(41\cdot16\cdot12\cdot13=102336\) marked CM inputs. The first three binomial moments vanish, and the cubic moment in the 13-torsion of \(E_1\) is \((219,614)\) with coordinates in \(\mathbb F_{883}\). In the chosen torsion basis the cubic coordinate is \((4,0)\). With twisting root \(423\) the point transports to \((560,452)\) on \(E\), which is six times the projected \(P_1=(60,318)\). The ordinary factor \(-6^{-2}\) turns the discrete logarithm 6 into 2 modulo 13. The complete calculation therefore gives \(\rho_{883}(z_0)\in\{2,11\}\), disjoint from the Kato values \(\{6,7\}\). [Complete checkpoint](heegner-genus-full-883-root25.json) · [Lean receipt arithmetic](../HeegnerGenusReceipt57715.lean)

In the notation of the comparison, \(m=0\). Equivalently the two primitive lines \(\mathscr K=\mathbb Z_{13}k\) and \(\mathscr Z=\mathbb Z_{13}z_0\) generate a direct summand of rank two in \(L\). One can see the independence directly from the two reduction rows. Their matrix on \((k,z_0)\) has rows \((1,8)\) and \((9,\pm2)\), with determinant \(\pm2-7\ne0\bmod13\). The separation would also survive an independent change of wild generator, which rescales a cubic residue by a cube in \(\mathbb F_{13}^\times\). The two cube cosets are \(\{2,3,10,11\}\) and \(\{4,6,7,9\}\). Consequently the cyclotomic cohomological trace image and the anticyclotomic genus trace image on \(L\) intersect in exactly \(13^rL\) for every \(r\).

## The third residue and the four remaining vectors

The complete run at 467 also covers 102336 marked inputs and gives the moment coordinates \((0,0),(0,0),(0,0),(0,5)\). Here the cubic point is \((286,206)\) on \(E_1\). The twisting root \(100\) transports it to \((92,229)\) on \(E\), five times the projected \(P_1=(17,27)\). After the same ordinary factor the result is \(\rho_{467}(z_0)\in\{6,7\}\), where \(7=-6\) modulo 13. [Complete 467 checkpoint](heegner-genus-full-467-root25.json) · [Lean receipt arithmetic](../HeegnerGenusReceipt57715.lean)

The matrix of the first height row and the reduction rows at 103, 883, and 467, in that order, has determinant 5 modulo 13. With \(\rho_{103}(z_0)=8\), write \(c\in\{2,-2\}\) and \(d\in\{6,-6\}\) for the reductions at 883 and 467 after coherent choices of signs. Solving the system leaves the following candidates in the rational basis.

| \(c\) | \(d\) | \(z_0\bmod 13\) | Divided logarithm | Cyclotomic self-height |
|---:|---:|---|---:|---:|
| \(2\) | \(6\) | \((10,0,6,10)\) | 0 | 0 |
| \(2\) | \(-6\) | \((4,3,5,2)\) | 2 | 1 |
| \(-2\) | \(6\) | \((7,12,3,4)\) | 12 | 3 |
| \(-2\) | \(-6\) | \((1,2,2,9)\) | 1 | 10 |

## The fourth residue selects the Heegner class

At \(l=13103\) use the quaternion seed \(\xi=113i+9\pi+9i\pi\), with \(\xi^2=D\). As before \(1+\xi\) kills the rational 2-torsion, so \((1+\xi)/2\) gives the maximal-order action. The primitive element of \(\mathbb F_{l^2}^{\times}\) is \(6+i\). For the split ideals above \(67,71,257\), the binomial extension degrees are \(3,7,8\), the chosen odd roots are \(61,15,27\), and the shifts modulo 41 are \(10,30,36\). Each ideal is used at most once in either direction, with up to three 2-steps to complete the cover.

The full run with level-32 eigenvalue 25 gives \((0,0),(0,0),(0,0),(7,0)\) as the moment coordinates. The cubic point \((6473,2526)\) on \(E_1\) maps under the twisting root \(2311\) to \((3541,9946)\) on \(E\), five times the generator \((10994,2692)\). The projection multiplier is \(1008=(l+1)/13\). The ordinary factor turns the logarithm 5 into 6 modulo 13. [Complete checkpoint](heegner-genus-full-13103-root25.json) · [Lean receipt and projection arithmetic](../HeegnerGenusReceipt57715.lean)

The reduction row \((1,7,6,5)\) takes values \(5,0,12,7\) in the table order. Only the fourth value is in \(\{6,-6\}\). With the normalization at 103 this gives \(z_0\bmod13=(1,2,2,9)\), divided logarithm 1 and cyclotomic self-height 10. The nonzero self-height determines the last edge of the Selmer determinant in the cyclotomic and anticyclotomic directions. [Two-variable calculation](congruent-heegner-two-variable-determinant-57715.md)
