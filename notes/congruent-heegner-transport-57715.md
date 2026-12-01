# Transporting the level-32 structure and using a genus character

For \(E_d\), \(d=57715\), the ordinary first-layer test requires marked CM points. The finite-field replay transports both level-32 markings through a full conductor-169 orbit at the inert prime 103. A second auxiliary field admits a genus-character construction entirely on \(X_0(32)\), with no translates at the primes dividing \(d\). The genus-character weighted trace and its augmentation-order argument remain open. [Initial finite-layer test](congruent-heegner-first-layer-57715.md) · [Exact transport replay](../heegner_transport_57715.py)

## Transport at 103

Use \(A_0:y^2=x^3-x\), \(I(x,y)=(-x,iy)\), and 103-Frobenius \(\Pi\). Write the maximal-order generator as \(\omega=(1+\xi)/2\), where \(\xi=32I+5\Pi+8I\Pi\) for \(D=-10191\). To get both level-32 markings, work over \(\mathbb F_{103^{16}}\). The \(103^2\)-Frobenius is \([-103]\) and \((-103)^8\equiv1\bmod64\), so this field contains the 64-torsion. The replay constructs it as \(\mathbb F_{103^2}[u]/(u^8-2-i)\). The norm of \(2+i\) is \(5\), a nonsquare at 103. Since \(103^2\equiv1\bmod8\), the binomial is irreducible by the finite-field binomial criterion. The two marked lines are the images of \(\omega-29\) and \(\omega-4\) on \(A_0[32]\). To evaluate \(\omega\) on a point \(2Q\) of order 32, use the explicit map \(1+\xi\) on \(Q\) of order 64.

Transporting a generator of a marking only requires the x-coordinates of its five successive doubles. For a pair of kernel points with abscissa \(c\), the contribution to Vélu's x-coordinate on \(y^2=x^3+a x+b\) is
\[
\frac{2(3c^2+a)}{x-c}+\frac{4(c^3+a c+b)}{(x-c)^2}.
\]
The replay checks it against direct point addition for the 13-isogenies and uses the chain of four remaining 2-kernel choices to recover the level-32 coordinates. Both markings give 13 distinct points in the conductor-169 orbit. All modular coordinates descend to \(\mathbb F_{103^2}\). Lean checks the paired Vélu identity and the maximal-order polynomial for the two roots modulo 32. [Lean identities](../HeegnerLevel32.lean)

## Replacing the large-level map with a genus character

Take
\[
F_{\mathrm g}=\mathbb Q(\sqrt{-57715\cdot37}),\qquad
M=F_{\mathrm g}(\sqrt{-57715})=F_{\mathrm g}(\sqrt{37}).
\]
The discriminants \(-57715\) and \(37\) are relatively prime and fundamental. The biquadratic discriminant is \(\operatorname{disc}(F_{\mathrm g})^2\), so \(M/F_{\mathrm g}\) is unramified. Let \(\chi\) be its quadratic class group character. On ideals of norm prime to the discriminant, it can be evaluated as \((37/\mathrm N\mathfrak a)\). At the representation level,
\[
T_{13}E_1\otimes\chi \simeq T_{13}E_d|_{G_{F_{\mathrm g}}},\qquad
L(E_1/F_{\mathrm g},\chi,s)=L(E_d,s)L(E_{37},s).
\]
This is the same quadratic genus factorization used by Tian, Yuan, and Zhang. Since \(2\) splits in \(F_{\mathrm g}\), \(X_0(32)\) supplies the level structure. Also \(13\) splits, \(103\) is inert, \(h(F_{\mathrm g})=656\), and the conductor-169 class count is \(102336\). The resulting finite sum has weights \(\chi(\mathfrak a)\binom{\lambda(\mathfrak a)}{3}\) and uses \(\pi_1\) directly. The ordinary correction from conductor 13 is constant over the 13-element quotient after the \(\chi\)-trace and its cubic weight sums to zero modulo 13. [Genus points and the congruent number problem](https://web.math.princeton.edu/~shouwu/publications/cn.pdf)

At 103, use \(\xi=33I+29\Pi+141I\Pi\). The exact norm computation gives \(\xi^2=-2135455\) and \(\xi\) acts as the identity on \(A_0[2]\). The two roots for \(\omega\) modulo 32 are \(8\) and \(25\). The replay enumerates one orbit with all 13 relative labels and computes the weighted level-32 images for both markings. For the local weight \(\binom j3\) with the chosen label \(j=0\), the sums in \(E_1[13]\) after multiplying by eight are \(0\) for the root 8 and \((30+30i,75+92i)\) for the root 25. These are single-orbit sums before the genus-character class group trace. The local label can have an offset in the full trace, and other orbits can cancel this contribution. [Replay with the genus-field option](../heegner_transport_57715.py)

## Companion derivative and the remaining Selmer step

The companion \(E_{37}\) has conductor \(32\cdot37^2\) and negative root number. The split Mellin formula gives
\[
L'(E_{37},1)=2\sum_{n\ge1}\frac{a_n}{n}W(cn),\qquad
W(x)=\int_1^\infty e^{-xt}\frac{dt}{t},\qquad
c=\frac{2\pi}{\sqrt{32\cdot37^2}} .
\]
A directed computation encloses the derivative between \(5.7\) and \(6\). It uses the Gaussian CM coefficients twisted by \((37/n)\), with \(0.030<c<0.0301\) following from \(3.141<\pi<3.142\) and \(209<\sqrt{32\cdot37^2}<209.31\). On a mesh with \(t_{j+1}/t_j=65/64\), the contribution of each exponential lies between its value at \(t_{j+1}\) divided by 65 and its value at \(t_j\) divided by 64. The code sums the positive and negative terms separately. The \(n>512\) tail uses \(|a_n|\le2n\) and \(W(x)\le e^{-x}/x\), and the \(c t\ge20\) tail uses the geometric series in \(n\). Gross–Zagier and Kolyvagin therefore give Mordell–Weil rank one and finite Tate–Shafarevich group for the companion. In particular
\[
L^{(3)}(E_1/F_{\mathrm g},\chi,1)=3L''(E_d,1)L'(E_{37},1),
\]
so this genus formulation has the same complex vanishing problem as the earlier auxiliary field. [Directed replay](../heegner_genus_companion_37.py)

The untwisted BCS theorem used for the previous auxiliary field assumes split conductor primes for the rational curve in its statement, and \(E_d\) has ramified conductor primes over \(F_{\mathrm g}\). The quadratic genus projection on \(X_0(32)\) has a natural norm-compatible Heegner class. A proof of the cubic lower bound here can use the direction of Howard's divisibility that bounds Selmer torsion by the square of the Heegner index. For that adaptation, the two CM lines are distinguished by split-prime inertia at the two primes of \(\mathbb Q(i)\) above 13. Each inertia acts surjectively on one line through the local cyclotomic character and trivially on the other. Their product gives the scalar \(-1\) in the image, which also lies in the image after restriction to the anticyclotomic pro-13 extension. Its central action gives Howard's residual \(H^1\)-vanishing hypothesis by Sah's lemma. An element over \(F_{\mathrm g}\) acting nontrivially on \(\mathbb Q(i)\) exchanges the CM lines, giving absolute residual irreducibility. The genus projection of the full Kolyvagin system and the resulting characteristic-ideal divisibility still require verification. [Howard's hypotheses and Kolyvagin bound](https://arxiv.org/pdf/1202.6340#page=8) · [Cornut–Vatsal fixed-character nonvanishing](https://webusers.imj-prg.fr/~christophe.cornut/papers/part1.pdf#page=7)
