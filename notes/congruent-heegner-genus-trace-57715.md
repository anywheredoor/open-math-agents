# Marked genus traces and a short cover of the class group

For \(F=\mathbb Q(\sqrt{-57715\cdot37})\), at \(p=13\) and \(\ell=103\), the genus-character construction reduces the desired finite trace to \(102336=656\cdot156\) points on \(X_0(32)\). The replay now computes two subsets of that trace exactly. It also supplies weighted isogeny paths to all 656 maximal-order classes. The entire trace has not yet been evaluated. [Genus-character construction](congruent-heegner-transport-57715.md) · [Residue calculations](../heegner_genus_trace_57715.py) · [Class group cover and weights](../heegner_genus_class_cover_57715.py)

## Kernel polynomials over the residue field

For an odd cyclic isogeny on \(A:y^2=f(x)=x^3+a x+b\), let \(H(X)=\prod_c(X-c)\) over the abscissas of the pairs of nonzero kernel points. The pair contribution from Vélu rewrites as
\[
\frac{4f(x)}{(x-c)^2}-\frac{2f'(x)}{x-c}+2(x-c).
\]
If the degree of \(H\) is \(m\), put \(s=H'/H\), \(t=s^2-H''/H\), and \(s_1=\sum c\). The normalized isogeny is
\[
X(x)=x+4f(x)t-2f'(x)s+2(mx-s_1),\qquad Y(x,y)=yX'(x).
\]
For the derivative use \(2\sum_c(x-c)^{-3}=H'''/H-3sH''/H+2s^3\). The target coefficients use the first three power sums of the kernel abscissas by Newton's identities. All coefficients descend to \(\mathbb F_{103^2}\) by scalar \(103^2\)-Frobenius. Thus a kernel obtained in one finite extension can transport level subgroups specified in another field without taking a compositum. Lean checks the pair identity. The replay matches the target curves against direct Vélu at 13. [Lean algebra](../HeegnerLevel32.lean)

## Exact subsets of the trace

The ramified ideals over \(5,7,17,37\) generate the full order-16 subgroup of the maximal class group. Exact ideal multiplication gives 16 pairwise distinct reduced forms. These ideals have order two also in the conductor-\(169\) class group, since their squares have rational generators prime to 13. Thus they have zero offset in the wild quotient. Their genus signs are \((-1,+1,-1,-1)\). For 5, 7, and 17 use \((37/q)\), and for 37 use \((-57715/37)\).

The replay transports the original 13 wild kernels along all 16 ideal classes, including both level-32 orientations. It finds nonzero cubic sums on those 208 inputs, namely \((88,8i)\) and \((12+48i,91+38i)\) for the roots 8 and 25, respectively. The lower moments are nonzero too.

The full local packet above one maximal-order class can be computed in \(\mathbb F_{103^{26}}\). It contains the 169-torsion since \((-103)^{13}\equiv1\bmod169\). Start with a generator \(P\) of order 169 whose first kernel is nonhorizontal. At the two 13-adic roots \(\rho,-\rho\) of the quadratic discriminant, choose a tame operator \(a+b\xi\) with eigenvalues \((\zeta,1)\bmod169\), where \(\zeta=2^{13}\bmod169\) has order 12. It cycles through the 12 nonhorizontal first kernels and has wild label zero. Within each first kernel the generators are \(P+j[13]\xi P\) for the corresponding tame translate \(P\). Their images under the first 13-isogeny have order 13 and are defined over \(\mathbb F_{103^2}\). The replay checks that all 12 first kernels are distinct and that each has 13 distinct second kernels. With its own initial origin, the cubic sum over this packet, before the class group trace, is \((8,68)\) for the root 8 and \((18+90i,20+2i)\) for the root 25. [Exact residue replay](../heegner_genus_trace_57715.py)

## Covering all maximal-order classes

The maximal class group has order \(656=16\cdot41\). Use at most three forward steps at a prime over 2 and, for each of \(79,137,313\), either no step or one step in either split direction. Exact reduced-form arithmetic shows that these candidates meet all 41 cosets of the ramified subgroup for either direction at 2. Selecting shortest paths gives at most four steps. For the level-32 eigenline use the opposite direction at 2 so each isogeny is injective on the marked subgroup. Three degree-two steps can use the opposite CM eigenspace in the existing 32-torsion. The orders of \(-103\) modulo \(79,137,313\) are \(3,17,26\), respectively. Each of these degrees divides \(103^2-1=10608\), and the binomial \(U^r-(2+i)\) is irreducible in these three degrees. Thus each can use a separate torsion field of bounded degree, followed by descent of its kernel polynomial.

The split-kernel replay constructs the two seed kernels for each of \(79,137,313\) by projecting a torsion point with \(\xi\). It checks the desired eigenvalue and descends the monic polynomial to the base field. In the order given by the ideal labels in the cover, the pairs of quotient \(j\)-invariants are \((34,20+9i)\), \((69,20+9i)\), and \((61+36i,80)\).

For the split ideal represented by \((q,(b+\sqrt D)/2)\), the required kernel is the \(-b\) eigenline of \(\xi\) modulo \(q\). The raw Fermat quotient of the principalized \((q,b)^{656}\) is divided modulo 13 by \(656\cdot12\cdot2\cdot4=4\bmod13\), with \(4\) the chosen root of \(D\bmod13\). This normalizes the relative offset to the local kernel action \(1+13\xi\). In the lattice model, the local action multiplies the lattice at 13 by \(1+13\xi\), while the prime-to-13 ideal isogeny replaces the lattice by its product with the inverse ideal. The two resulting signs cancel in this relative normalization. The replay computes these signs and offsets for all path steps, with opposite offsets on the conjugate split ideals. The remaining operation is to evaluate those horizontal paths and sum the labelled vertical packets. Neither computed subset gives a bound on the full Heegner coefficient because the other packets can cancel it.
