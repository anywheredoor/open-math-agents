# A first-layer test for the cubic Heegner term of \(E_{57715}\)

Let \(E_d:y^2=x^3-d^2x\), \(d=57715\), and \(F=\mathbb Q(\sqrt{-4825799})\). At \(p=13,29\), the previous calculation gives augmentation order \(e\geq 3\) for the ordinary anticyclotomic Heegner class. It also gives its first height radical as the kernel of the cross-height row \(v_p\) on the four rational generators. Three explicit finite-field reductions at each \(p\) detect every class in this radical modulo \(p\). The six tests of the actual Heegner class remain to be evaluated. [Cross-heights and lower bound](congruent-heegner-cross-heights-57715.md) · [Auxiliary field](congruent-heegner-companion-57715.md)

## Extracting the cubic class

Write \(F_n/F\) for the \(n\)-th anticyclotomic layer, \(q=p^n\), and \(\sigma\) for a compatible generator. In its group ring put
\[
V=\sigma-1,\qquad D_j=\sum_{i=0}^{q-1}\binom{i}{j}\sigma^i.
\]
The coefficient at the wrap from \(i=q-1\) to \(0\) gives \(VD_j=\binom qj-\sigma D_{j-1}\) for \(j>0\). At \(p>3\), the first three positive binomial coefficients on the right are divisible by \(q\). Thus \(V^3D_3=-D_0\bmod q\).

The compact ordinary Selmer complex specializes at \(V=0\) by derived base change. The kernel of specialization on \(H^1\) is \(VH^1\), by the exact sequence of multiplication by \(V\). The base \(H^1\) is the \(p\)-adic Mordell–Weil lattice here. The finite \(p\)-primary Tate–Shafarevich group has zero Tate module, the bad Tamagawa factors are powers of two, and the primes above \(p\) are nonanomalous. In particular the base \(H^1\) is \(p\)-torsion-free. Therefore a class vanishing at rational augmentation already vanishes at integral augmentation. Apply this successively to the Heegner class \(\kappa_\infty\) and its first two quotients by \(V\) to write \(\kappa_\infty=V^3z_\infty\) integrally.

Let \(z_0\) be the specialization of \(z_\infty\). The norm \(D_0\) is restriction composed with corestriction, so
\[
D_3\kappa_n=-\operatorname{res}_{F_n/F}z_0\bmod p^n.
\]
This also holds in the Mordell–Weil quotient because the points defining \(\kappa_n\) and \(z_0\) map there by the Kummer injection. The residual representation over \(F\) is irreducible, so \(E(F_n)[p]=0\). Indeed, invariants under the normal subgroup for \(F_n\) would make the representation factor through a finite \(p\)-group, which has only the trivial irreducible representation over \(\mathbb F_p\). Thus restriction of the base Mordell–Weil quotient modulo \(p^n\) is injective.

The first ordinary Bockstein puts \(z_0\) in the rational three-plane \(\ker v_p^{\mathsf T}\). The rational basis is \(p\)-saturated and \(p\) is odd, so the plus part of the integral lattice has the same four generators. A nonzero first-layer test proves \(e=3\). If all three tests vanish, \(z_0\) is divisible by \(p\) and higher layers can test further digits.

## Test primes and reduction rows

Choose \(\ell\ne p\) inert in both \(F\) and \(\mathbb Q(i)\), of good reduction for \(E_d\), with \(v_p(\ell+1)=1\). The rational ideal \((\ell)\) is principal in each ring-class ideal group of conductor prime to \(\ell\). Hence it splits completely over \(F\) in every relevant ring class field. Every CM point can be reduced over \(\mathbb F_{\ell^2}\), where the source modular point is supersingular. The target \(E_d\) has trace zero over \(\mathbb F_\ell\). Its squared Frobenius acts as \([-\ell]\), so \(E_d(\mathbb F_{\ell^2})=E_d[\ell+1]\) and multiplication by \(m_\ell=(\ell+1)/p\) kills every contribution that is prime to \(p\). [Cornut, reduction of CM points at inert primes](https://webusers.imj-prg.fr/~christophe.cornut/papers/mcinv_published.pdf#page=12)

For each \(\ell\) the table gives the coordinates of \([m_\ell]\overline{P_i}\) relative to \([m_\ell]\overline{P_1}\) in the rational subgroup of order \(p\).

| \(p\) | \(\ell\) | Generator | Row |
|---:|---:|---|---|
| 13 | 311 | \((139,37)\) | \((1,7,2,1)\) |
| 13 | 1039 | \((263,217)\) | \((1,2,11,8)\) |
| 13 | 1091 | \((235,992)\) | \((1,4,4,12)\) |
| 29 | 2203 | \((1845,1423)\) | \((1,13,3,3)\) |
| 29 | 3943 | \((1700,2502)\) | \((1,3,26,27)\) |
| 29 | 4523 | \((143,1584)\) | \((1,10,22,0)\) |

Prepend \(v_{13}\equiv(2,8,0,3)\) or \(v_{29}\equiv(19,18,6,22)\) to the corresponding three rows. The determinants are \(5\bmod 13\) and \(26\bmod 29\). Thus the three tests at each \(p\) jointly distinguish every element of the first height radical modulo \(p\). [Exact group arithmetic replay](../heegner_finite_layer_57715.py) · [Lean coefficient and determinant checks](../CongruentHeights57715.lean)

## The finite sum to evaluate

Let \(H_{p^2}\) be the ring class field of conductor \(p^2\). Since \(p\) splits in \(F\) and \(p\nmid h_F=3560\), \(F_1\) is its degree-\(p\) subextension and \(H_p\cap F_1=F\). Let \(\lambda:\operatorname{Pic}(\mathcal O_{p^2})\to\mathbb Z/p\) map a class to its exponent of \(\sigma\) on \(F_1\), and represent the exponent by an integer from \(0\) to \(p-1\). If \(Y_{p^2}^{\mathfrak a}\) is the image of the CM point under a modular parametrization of \(E_d\), the test at \(\ell\) is
\[
[m_\ell]\sum_{\mathfrak a\in\operatorname{Pic}(\mathcal O_{p^2})}
   \binom{\lambda(\mathfrak a)}{3}\overline{Y_{p^2}^{\mathfrak a}}
\quad\text{in }E_d(\mathbb F_{\ell^2})[p].
\]
The lower-conductor correction in the ordinary regularization is constant over \(F_1\) after trace. Its coefficient is \(\sum_{i=0}^{p-1}\binom{i}{3}=\binom p4\equiv0\bmod p\). The remaining factor \(\alpha^{-2}\) is a \(p\)-adic unit. Thus this sum gives \(-[m_\ell]\overline{z_0}\) up to a unit when \(\kappa_\infty\) uses the same modular parametrization. [Burungale–Castella–Skinner–Tian, formula (1.2)](https://web.math.ucsb.edu/~castella/CM-Q.pdf#page=5)

The labels \(\lambda(\mathfrak a)\) can be found without constructing the ring class field. Extend a representative prime to \(p\) to \(\mathcal O_F\), and let \(\beta\) generate the \(3560\)-th power of the resulting ideal. If \(u=\beta/\bar\beta\bmod p^2\) at one chosen \(p\)-adic embedding, then \((u^{p-1}-1)/p\bmod p\) is \(\lambda(\mathfrak a)\) for a suitable generator \(\sigma\). Indeed the prime-to-\(p\) exponent \(3560\) places the class in the local kernel of the class group quotient, where the split local unit ratio identifies the quotient with \((\mathbb Z/p^2)^\times\) up to inversion. The power \(p-1\) then kills the part of order prime to \(p\). The existing ideal principalization arithmetic computes this unit ratio.

## A level-32 parametrization for the sum

The large modular parametrization can be expressed using translates of a degree-two isogeny from \(X_0(32)\). Fix \(\pi_1:X_0(32)\to E_1\) sending \(\infty\) to the identity, and \(\chi=\left(\frac{-d}{\,\cdot\,}\right)\), a primitive quadratic character of conductor \(d\). The sum in the group law of \(E_1\) is
\[
T(z)=\sum_{a\bmod d}\chi(a)\,\pi_1(z+a/d).
\]
For \(\gamma=\left(\begin{smallmatrix}A&B\\C&D_\gamma\end{smallmatrix}\right)\in\Gamma_0(32d^2)\), choose \(b=aD_\gamma A^{-1}\bmod d\). Then the product of the matrices for translation by \(a/d\), \(\gamma\), and translation by \(-b/d\) lies in \(\Gamma_0(32)\). Also \(b=aA^{-2}\bmod d\), so \(\chi(b)=\chi(a)\). This proves the sum is invariant under \(\Gamma_0(32d^2)\).

For the invariant differential, summing translations multiplies the \(n\)-th Fourier coefficient by \(\tau(\chi)\chi(n)\), where \(\tau(\chi)^2=-d\). The inverse twist \(E_1\to E_d\) divides the differential by \(\tau(\chi)\) after a choice of square root. The resulting map is a modular parametrization of \(E_d\). Its formal expansion at \(\infty\) is fixed by Galois because the action on the \(d\)-th roots of unity changes the sum by the same sign as the action on the inverse twist. Thus one may use the level-32 model \(y^2=x^3+4x\) and its explicit two-isogeny to \(E_1\). [Level-32 model, Proposition 2.1](https://www.intlpress.com/site/pub/files/_fulltext/journals/cjm/2014/0002/0001/CJM-2014-0002-0001-a004.pdf#page=7)

There is also a description of the translates in terms of cyclic subgroups. Let \(P\) generate the level-\(d^2\) subgroup of a source elliptic curve \(A\), and choose \(Q\) with a prescribed primitive Weil pairing \(e_{d^2}(P,Q)\). For \(a\in(\mathbb Z/d)^\times\), take the level-32 point on \(A/\langle aP+dQ\rangle\), with level-32 subgroup induced by the original point. Over \(\mathbb C\), with \(P=1/d^2\) and \(Q=z/d^2\), this is the isogeny induced by multiplication by \(d\) to the lattice for \(z+a/d\). Replacing \(P\) by \(uP\) changes the label \(a\bmod d\) by a square when the Weil pairing is kept fixed, so it preserves \(\chi(a)\). This gives the character weights directly from the level structure. All the isogeny degrees are prime to the test primes, and the translation sum is still unevaluated.

The first-layer calculation concerns the \(p\)-adic Heegner class. The rational BSD rank equality for this example still requires the complex identity \(L''(E_{57715},1)=0\).
