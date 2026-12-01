# The ordinary Selmer module and the complex orders in the genus tower

Let \(E=E_{57715}\), \(p=13\), \(F=\mathbb Q(\sqrt{-37\cdot57715})\), and \(F_n/F\) be its degree-\(13^n\) anticyclotomic layer. Write \(\Lambda=\mathbb Z_{13}[[V]]\) with \(V=\gamma-1\) and \(X=\operatorname{Sel}_{13^\infty}(E/F_\infty)^\vee\). The primitive cubic residue gives the integral ordinary module
\[
X\simeq\Lambda\oplus(\Lambda/(V))^2\oplus(\Lambda/(V^2))^2.
\]
Consequently
\[
\operatorname{rank}E(F_n)=13^n+4,\qquad
\Sha(E/F_n)[13^\infty]\simeq(\mathbb Z/13^n)^2.
\]
All nontrivial finite anticyclotomic character factors have complex order one. The difference between analytic and Mordell–Weil rank in each full layer is therefore exactly the difference already present for \(E/\mathbb Q\). [Cubic residue and index bound](congruent-heegner-genus-full-57715.md)

## Base and control conditions

The plus and minus summands over \(F\) are \(E_{57715}\) and \(E_{37}\) over \(\mathbb Q\). Since \(p\) is odd, the idempotents for restriction and corestriction give the direct sum also on the primary Tate–Shafarevich groups. The first summand has zero 13-primary group by the earlier split-ordinary cyclotomic calculation. The second has the same vanishing by a small calculation with the existing Gaussian modular-symbol evaluator. At 13 the companion has \(a_{13}=-6\), so the ordinary inverse is \(2\bmod13\). The two symbols at the origin and the level-13 mass vanish. The raw denominator-\(169\) buckets, in the order of the exponents of \(1+13\), are
\[
(8,-8,-8,-32,120,56,-56,-120,32,8,8,-8,0).
\]
The raw linear coefficient is \(5\bmod13\), and the stabilized coefficient is \(2^2\cdot5=7\bmod13\). Here the quadratic character of conductor 37 is even, so the real part of the convolution of level-32 symbols gives the plus symbol. The Gauss sum and the real-period scaling cancel as before, leaving a \(13\)-unit normalization. The constant character value is zero by the negative complex sign. Rubin's ordinary CM main conjecture gives characteristic ideal \((T)\) for the companion cyclotomic module. Greenberg's absence of finite submodules makes its underlying \(\mathbb Z_{13}\)-module free of rank one. The rational rank-one subgroup exhausts the discrete Selmer group under restriction, since there is no 13-torsion in the cyclotomic tower. Thus the base primary group vanishes. [Symbol calculation and control method](congruent-cyclotomic-jet-57715.md) · [Source of the replay](../congruent_cyclotomic_jet.c) · [Lean arithmetic](../HeegnerGenusTower57715.lean)

Use the ordinary self-dual Iwasawa Selmer complex \(C\) for \(E/F_\infty\). The Weil pairing gives the symplectic condition. At primes above 13 the curve is good ordinary and nonanomalous, so the unramified quotient has no residual fixed vectors. This stays true in the totally ramified finite layers. Away from 13 the geometric component groups have order prime to 13. At odd primes of \(d\) the curve over \(F\) is an unramified twist of the good curve \(E_1\), and at 2 the component group is prime to 13. Absolute residual irreducibility gives the required absence of global invariants. Thus the ordinary Selmer complex is perfect of amplitude \([1,2]\), is skew-Hermitian self-dual with shift three, and satisfies derived control. Its \(H^1\) is the compact ordinary Selmer group and its \(H^2\) is \(X\) up to the usual involution. The finite-layer \(H^2\) identifies with the usual Selmer dual, since the local nonanomalous hypothesis removes the extended Selmer correction. [Nekovář, §§8.10 and 9.7](https://www.ochiai.math.sci.titech.ac.jp/nekovarbook.pdf) · [Pottharst, Propositions 2.8 and 2.9](https://arxiv.org/pdf/0805.2508#page=9)

## Integral calculation

Choose a minimal free model \(C=[C^1\xrightarrow{B}C^2]\) over \(\Lambda\). In the previous computation \(\kappa_\infty=V^3z\), and \(z|_{V=0}\) is nonzero in the Mordell–Weil lattice modulo 13. Its image in \(H^1(C\otimes_\Lambda^{\mathrm L}\mathbb F_{13})\) is nonzero by the exact multiplication-by-13 sequence after augmentation, or by mapping to the global Kummer class. Since \(C\) has no degree-zero term, the vector \(z\in C^1\) has a unit coordinate. Howard's rank-one assertion gives that any vector \(w\in H^1(C)\) is a multiple of \(z\) over the fraction field. Comparing their coordinates at the unit coordinate of \(z\) shows \(w\in\Lambda z\). Hence \(H^1(C)=\Lambda z\) integrally, and the Heegner index is exactly \((V^3)\) including the prime \((13)\). [Unit-coordinate calculation in Lean](../HeegnerGenusTower57715.lean)

Howard's index bound, including at \((13)\), gives \(\operatorname{char}(X_{\mathrm{tors}})\mid(V^6)\). The characteristic-zero elementary exponents are \(1,1,2,2\), so the characteristic ideal is \((V^6)\). This is equality with the square of the genus-character Heegner index over the full integral anticyclotomic algebra. [Howard, Theorem 2.2.10 and the final paragraph of its proof](https://arxiv.org/pdf/1202.6340#page=26) · [Genus-twisted system](congruent-heegner-genus-kolyvagin-57715.md)

The skew-Hermitian duality gives an isomorphism of the two minimal free complexes, since a quasi-isomorphism of minimal bounded free complexes over a local ring is a termwise isomorphism. It sends \(z\) to a covector with a unit coordinate in the degree-one term of the dual complex. This is a surjection \(C^2\to\Lambda\) killing the image of \(B\). Splitting off the primitive summands in both degrees gives \(X=\Lambda\oplus Y\), where \(Y\) is torsion and has a free resolution of length one. Auslander–Buchsbaum gives depth at least one. Thus \(Y\) has no nonzero finite submodule. The local exponents at \(V\) are at most two, and all other height-one localizations of \(Y\) vanish. Both \(V^2Y\) and the 13-torsion submodule therefore have codimension-two support, hence vanish. Thus \(Y\) is free of rank six over \(\mathbb Z_{13}\) with a square-zero operator \(N=V|_Y\) of rank two.

At the base, \(X/VX\simeq\mathbb Z_{13}^5\) from the primary Tate–Shafarevich vanishing, so \(NY\) is saturated in \(Y\). Choose a basis \(a_1,a_2\) of \(NY\), choose \(b_i\) with \(Nb_i=a_i\), and extend \(a_1,a_2\) to a basis \(a_1,a_2,c_1,c_2\) of \(\ker N\). These form a basis of \(Y\) giving two cyclic modules \(\Lambda/(V^2)\) and two modules \(\Lambda/(V)\). For \(\omega_n=(1+V)^{13^n}-1\), its action on \(Y\) is \(13^nN\). Derived control gives \(H^2(C\otimes_\Lambda^{\mathrm L}\Lambda/(\omega_n))=X/\omega_n X\), and hence the exact finite-layer structure
\[
X/\omega_n X\simeq\mathbb Z_{13}[\operatorname{Gal}(F_n/F)]
\oplus\mathbb Z_{13}^{4}\oplus(\mathbb Z/13^n)^2 .
\]
The finite summand is the dual of the primary Tate–Shafarevich group and has trivial \(\operatorname{Gal}(F_n/F)\)-action. The free part gives the asserted rank. The same minimal presentation identifies \(E(F_n)\otimes\mathbb Z_{13}\) with \(\mathbb Z_{13}[\operatorname{Gal}(F_n/F)]\oplus\mathbb Z_{13}^4\) as a module. Indeed the minimal differential can be taken to be \(\operatorname{diag}(0,V,V,V^2,V^2)\), and over the finite group ring the kernels of \(V\) and \(V^2\) are both the norm line.

## The complex factors throughout the tower

For every nontrivial finite-order character \(\psi\) of \(\operatorname{Gal}(F_\infty/F)\), the specialization \(z_\psi\) remains nonzero modulo the uniformizer in the \(p\)-adic coefficient ring. Reduction of the specialization sends \(V\) to zero and identifies its residual Kummer class with the same nonzero class of \(z|_{V=0}\). Residual invariants vanish, so the global integral \(H^1\) for this specialization is torsion-free. Multiplying by \((\psi(\gamma)-1)^3\) therefore leaves a nonzero class after inverting 13. The specialized ordinary class is the Kummer class of the \(\chi\psi\)-weighted Heegner point, up to a nonzero ordinary factor. At a primitive character the correction from the lower conductor is killed by the character. Complex Gross–Zagier at conductor \(13^{n+1}\) now gives
\[
L'(E_1/F,\chi\psi,1)\ne0,\qquad
\operatorname{ord}_{s=1}L(E_1/F,\chi\psi,s)=1.
\]
Here \(2\) splits in \(F\), the only prime of level 32, and the conductor \(13^{n+1}\) is prime to 32. The weighted Heegner point lies on the same \(X_0(32)\) branch. A nonzero point in the character component has positive Hermitian Néron–Tate norm in any complex embedding. [Cai–Shu–Tian, Theorem 1.1 for a primitive ring-class character of conductor \(c\)](https://msp.org/ant/2014/8-10/ant-v8-n10-p05-p.pdf#page=5)

If \(r=\operatorname{ord}_{s=1}L(E/\mathbb Q,s)\), Artin formalism and the rank-one companion give the exact identity
\[
\operatorname{ord}_{s=1}L(E/F_n,s)=(r+1)+(13^n-1)=13^n+r.
\]
Thus every new character component satisfies the rank equality individually. The remaining complex question in the tower is the trivial-character factor, where \(r=2\) or \(4\) is still undecided. The exact residue, integral module, and nontrivial-character complex derivatives leave the same \(L''(E,1)=0\) to be proved.

There is no limiting argument from these finite characters alone in the complex topology. Their character group is discrete in the compact-open topology: a character of odd order \(q>1\) has \(\sup_{g\in\Gamma}|\psi(g)-1|=2\cos(\pi/(2q))\). This stays bounded away from zero as \(q=13^n\) increases. The derivatives above are in the complex variable \(s\) at each fixed character. To constrain the untwisted third derivative via the other factors one needs a relation beyond pointwise complex Gross–Zagier.
