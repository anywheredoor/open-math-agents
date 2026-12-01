# Computing the level-32 map and a conductor-169 CM orbit at 103

The first-layer cubic Heegner test for \(E_{57715}\) involves two computations: enumerate the oriented conductor-\(p^2\) CM inputs and evaluate the modular parametrization on them. At \(p=13\) a smaller auxiliary field gives 14,976 CM classes. At the inert prime \(103\) an explicit CM embedding and two 13-isogenies give the reduction of one such input curve, and an endomorphism on its predecessor gives all 13 second kernels with their relative anticyclotomic labels. The level-32 map now has an explicit formula in terms of a chain of 2-isogenies. [First-layer test](congruent-heegner-first-layer-57715.md)

## The level-32 map

Write the source of an oriented 2-isogeny as \(y^2=x(x^2+a x+b)\) with kernel \((0,0)\). The quotient with normalized differential has coefficients \((-2a,a^2-4b)\), and the dual kernel is again \((0,0)\). The next kernel in a cyclic chain is one of the other two 2-torsion points. Its abscissa is \(a+2r\) with \(r^2=b\), where the choice of sign of \(r\) specifies the kernel. Translating that root to zero gives the recurrence
\[
a_{j+1}=a_j+6r_j,\qquad b_{j+1}=4r_j(a_j+2r_j).
\]
A cyclic 32-isogeny gives four successive signs \(r_0,r_1,r_2,r_3\). For \(u_j=r_{j+1}/(2r_j)\), the recurrence reads
\[
u_j^2=a_j/r_j+2,\qquad u_{j+1}^2=(u_j+2)^2/(2u_j).
\]
Writing the three ratios as \(u,v,w\), the functions
\[
x=(u+2)/v,\qquad y=x(v+2)/w
\]
satisfy \(y^2=x^3+4x\). In fact \(x^2=2u\) and \(((v+2)/w)^2=2v=x+4/x\). On the locus \(x^4(x^4-16)\ne0\) the inverse recovers \(u=x^2/2\), \(v=(x^2+4)/(2x)\), and \(w=(v+2)x/y\). One then starts with \(r_0=1\), \(a_0=u^2-2\), \(b_0=1\) up to geometric scaling and builds the chain back by the recurrence. Scaling an original cubic multiplies all four signed roots by the same factor, so this is a coordinate on the coarse moduli curve.

The forgetful \(j\)-invariant is
\[
j=\frac{(x^8-16x^4+16)^3}{x^4(x^4-16)}.
\]
Indeed \(a_0/r_0=x^4/4-2\), and \(j=256((a_0/r_0)^2-3)^3/((a_0/r_0)^2-4)\). At the cusp \(\infty\) the level subgroup is multiplicative. On each Tate degeneration the nondual smooth 2-torsion branch has \(a_j=2r_j\) and \(r_{j+1}=4r_j\) in the limit. Thus \(u=v=w=2\) at that cusp, giving \((2,4)\) of order four on this model. Translate by \(-(2,4)\) before the degree-two isogeny to \(E_1:y^2=x^3-x\). The translation is killed by the projection to the 13-primary subgroup.

Lean checks the quotient equation, shift recurrence, coordinate equation, and \(j\)-map polynomial reductions. The finite-field replay enumerates all 48 cyclic 32-isogenies from \(j=1728\) over \(\mathbb F_{103^2}\). They give the 24 points of the independently enumerated \(j=1728\) fiber, each with multiplicity two from the extra automorphism. [Lean identities](../HeegnerLevel32.lean) · [Finite-field replay](../heegner_level32_57715.py)

## The smaller auxiliary field

Take \(F'=\mathbb Q(\sqrt{-10191})\). Its discriminant is \(-3\cdot43\cdot79\equiv1\bmod8\). At \(5,7,17,97,13\) the respective nonzero square roots are \(2,1,3,24,1\), giving the ordinary split and Heegner hypotheses. The primitive reduced forms give class number 96, and the order of conductor \(13^2\) has class number \(96\cdot12\cdot13=14976\). This is about one thirty-seventh of the first-layer class count of the earlier auxiliary field at \(13\).

The companion twist is \(E_{588173565}\), of negative sign since \(588173565\equiv5\bmod8\). Its \(14\times14\) Monsky matrix has rank 13, giving full \(2^\infty\)-Selmer corank at most one. The rank-zero converse for CM curves rules out corank zero by the sign. The pointwise \(2\)-converse preprint then gives analytic and Mordell–Weil rank one and finite Tate–Shafarevich group. With that preprint, the ordinary anticyclotomic Selmer base has dimension five over \(\mathbb Q_{13}\). The first anticyclotomic height pairs the plus space of dimension four with the minus line, so its rank is at most two even without a cross-height computation. The characteristic-ideal argument for the original auxiliary field now gives the same lower bound \(e\ge3\) over \(F'\). [CM rank-zero converse](https://annals.math.princeton.edu/2026/203-1/p01) · [Pointwise 2-converse](https://github.com/openai/math/blob/main/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/build/sections/introduction.tex) · [Characteristic-ideal argument](congruent-heegner-cross-heights-57715.md)

## A maximal-order embedding and a complete orbit of second kernels

Work at \(\ell=103\), inert in both \(F'\) and \(\mathbb Q(i)\), with \(\ell+1=8\cdot13\). Start from \(A_0:y^2=x^3-x\) over \(\mathbb F_{103^2}\). Let \(I(x,y)=(-x,iy)\) and \(\Pi\) be rational 103-Frobenius. The relations \(I^2=-1\), \(\Pi^2=-103\), and \(\Pi I=-I\Pi\) give
\[
\xi=32I+5\Pi+8I\Pi,\qquad \xi^2=-10191.
\]
On \(A_0[2]\), \(\xi\) acts as the identity because the 2-torsion is rational over \(\mathbb F_{103}\). Thus \(1+\xi\) factors through multiplication by two and \((1+\xi)/2\) gives an embedding of the maximal order of \(F'\) in the geometric endomorphism ring. Deuring lifting and reduction of prime-to-103 torsion realize the oriented curve as the reduction of a maximal-order CM input. [Deuring lifting and normalized optimal embeddings](https://doi.org/10.1155/IMRN.2005.2695)

Take the 13-isogeny \(\phi:A_0\to A_1\) with kernel generated by \((88,8i)\). Its line is not invariant under \(\xi\), so the lifted CM conductor becomes 13. The dual line on \(A_1\) is generated by \((98,38)\). The kernel generated by \((11,101i)\) differs from this line, so the second step increases the conductor to 169. Its quotient model is \(y^2=x^3+22x+15\), with \(j=69\).

On \(A_1[13]\), the action of \(13\xi\) is the explicitly evaluable endomorphism \(N=\phi\,\xi\,\widehat\phi\). It is square zero and its image is the dual line. For the chosen second kernel generator \(S\), the replay verifies \(NS\ne0\). The local unit \(1+13\xi\) generates the conductor-\(169\)/conductor-\(13\) class group kernel, because at the two places above 13 its unit ratio differs from 1 by an element of valuation one. Thus \(S+jNS\), \(0\le j<13\), gives the 13 second kernels with their relative labels up to inversion. The replay computes all quotient \(j\)-invariants in this order. Some geometric \(j\)-invariants repeat, so the kernels and their level structures must be carried through the weighted trace. [CM orbit replay](../heegner_cm_seed_57715.py)

The remaining finite calculation needs the transported level \(32\cdot57715^2\) structure on the CM inputs, the other conductor-13 orbit representatives, and the signed translation sum. The finite-field orbit and the level-32 map do not imply the complex vanishing \(L''(E_{57715},1)=0\).
