# A smaller division field for the CM rank correction

Let $E=E_d:y^2=x^3-d^2x$, $K=\mathbb Q(i)$, and let $p$ be an odd inert auxiliary prime of good reduction. Use $R=\mathbb Z[i]/p^n$, $C=R^\times$, $T=R^r$, $H=T\rtimes C$, and $G=H\rtimes\langle c\rangle$ for the full level-$n$ Kummer groups in the [prime residue calculation](kummer-involution-prime-residues.md). Write $S=\mathbb Z/p^n$, $B=S^\times$, $J_H=T^c\rtimes B$, and $J=J_H\rtimes\langle c\rangle=C_G(c)$. In particular $T^c=S^r$. Define the intermediate fields
\[
M_n=L_n^{J_H},\qquad M_n^+=L_n^J.
\]
Then $M_n$ contains $K$ and is stable under $c$, and $[M_n:K]=[M_n^+:\mathbb Q]=(p+1)p^{n-1+nr}$. This is the number of involutions outside $H$. The extension $M_n/M_n^+$ is quadratic. The field $M_n^+$ has exactly $1+p^{nr}$ real embeddings. Indeed, an embedding corresponding to $gJ$ is real precisely when $g^{-1}cg\in J$. Each element of $c^G\cap J$ accounts for $|C_G(c)|/|J|=1$ such coset. These elements are $(0,c)$ and all $(v,-c)$ with $v\in S^r$. Hence $M_n^+$ is generally mixed-signature, and $M_n$ generally is not a CM field in the sense of being totally imaginary quadratic over a totally real field.

## Pointwise identification of the square distribution

For $x\in H$, let $A(x)=\#\{g\in G\setminus H:g^2=x\}$ and let $\Pi=\operatorname{Ind}_{J_H}^H 1$, the permutation character of $H/J_H$. Then
\[
A(x)=\Pi(x).
\]
Here is a direct counting proof. Write $x=(w,d)$ and write $g=(v,uc)$ with $u\in C$. The square equation is $N(u)=d$ and $(1+u c)v=w$. If $d\notin B$, there are no roots and no fixed cosets. Suppose $d\in B$. A coset of $H/J_H$ over $aB\in C/B$ has a translation coordinate in $T/aS^r$. Its fixed-point equation is $w\equiv(1-d)x_0\pmod{aS^r}$. If $d\not\equiv1\pmod p$, this equation has exactly one solution for each $aB$. Also each norm root $u$ gives one solution because $(1+u c)(1-u c)=1-d$ is invertible. Both counts are then $|C/B|$.

If $d\equiv1\pmod p$, let $b\in B$ be the unique square root of $d$ congruent to one modulo $p$, and put $k=\min(v_p(1-d),n)$, with $k=n$ if $d=1$. The norm roots $u$ correspond bijectively to $aB$ through $u=b a/\bar a$. Multiplication by $a$ conjugates $1+b c$ to $1+u c$. On $S^r\oplus iS^r$, the map $1+b c$ is multiplication by $1+b$ and $1-b$ on the two summands. The first multiplier is a unit, and $1-b$ has capped valuation $k$. Thus the image of $1+u c$ is $aS^r+p^k T$, and its kernel has size $p^{kr}$. The fixed-coset equation has the same image criterion and the same fiber size, since on $T/aS^r$ multiplication by $1-d$ has capped valuation $k$. Equivalently, its solution corresponds to the negative component of the square root divided by $1+b$, with the positive component determined uniquely. Summing over the matched $u$ and $aB$ proves the identity. [General fiber bijection and a finite test in Lean](../KummerInvolutions.lean)

The permutation character $\widetilde\Pi=\operatorname{Ind}_{J}^G1$ restricts to $\Pi$ because $G=HJ$. In fact it counts the complex conjugations commuting with an element of $G$, by identifying $G/J$ with the conjugacy class of $c$. For every class function $f$ on $G$, the arithmetic term of the [prime trace formula](kummer-involution-prime-residues.md#an-exact-residue-carrying-both-invariants) is therefore
\[
D_f=\tfrac12\langle f|_H,\Pi\rangle_H.
\]
In particular $\Pi$ is multiplicity free, since its multiplicity at an irreducible $\chi$ is the twisted square average [computed there](kummer-involution-prime-residues.md#which-finite-characters-contribute-to-the-arithmetic-correction), which is zero or one.

For a separate arithmetic replay with $r=1$, count the squares of all $hc$ and independently count $h j h^{-1}$ for all $(h,j)\in H\times J_H$. Dividing the second count by $|J_H|$ gives $\Pi$ pointwise. The two counts agreed at all 5832 elements for $p=3,n=2$ and all 2352 elements for $p=7,n=1$. At the identity the counts after normalization are 108 and 56, respectively.

Let $b_{\rm an}(F)=\operatorname{ord}_{s=1}L_F(\psi\circ N_{F/K},s)$ for the intermediate fields containing $K$. When $c$ stabilizes $F$, it equals $r_{\rm an}(E/F)/2$, since conjugation exchanges the two norm-pullback factors of $L(E/F,s)$. In these cases $F=F^+(i)$ with $F^+=F^{\langle c\rangle}$. Since the $-1$ quadratic twist of $E_d$ is isomorphic to $E_d$, Artin formalism also gives $b_{\rm an}(F)=r_{\rm an}(E/F^+)$. On the arithmetic side multiplication by $i$ identifies the anti-invariants of $c$ with its invariants, so $\operatorname{rank}E(F)/2=\operatorname{rank}E(F^+)$. Artin induction for $\Pi$ now gives the smaller-field identity
\[
2\operatorname{Res}_{s=1}\sum_{\ell\ \mathrm{good,unram.}}
   \widetilde\Pi(g_\ell)a_\ell(\log\ell)\ell^{-s}
=\langle\Pi,\Pi\rangle_H-r_{\rm an}(E/M_n).
\]
The explicit integer here counts the irreducible constituents, with each weighted once. From the rational translation-character count it is
\[
\langle\Pi,\Pi\rangle_H=(p+1)p^{n-1}+
 \sum_{m=1}^{n}p^{n-m}\frac{p^{mr}-p^{(m-1)r}}{\varphi(p^m)}.
\]
For $r=4$, $p=11$, $n=1$, this uses a field of degree $175692$ over $K$ and a known correction of $1476$, compared with degree $120\cdot11^8$ over $K$ for the full division field.

## Splitting off the one-point contributions

Keep the torsion level $n$ fixed and put $A_n=L_n^{T\rtimes B}$, a field of degree $(p+1)p^{n-1}$ over $K$. Its character is $\Pi_{\rm ab}=\operatorname{Ind}_{T\rtimes B}^H1$. Its constituents are exactly the supported irreducibles with trivial translation action.

For a primitive rational vector $q=(q_1,\ldots,q_r)$ modulo $p^m$ and $0\le k\le m$, project the translation via
\[
(v_1,\ldots,v_r)\mapsto \sum_i q_i v_i\pmod{p^k}.
\]
This is a surjection $H\to R_k\rtimes C$, with the same Cartan multiplier reduced on $R_k$. The field fixed by its kernel is generated over $K(E[p^n])$ by the $p^k$-division points of $P_q=\sum_i q_i P_i$. Let $M(q,k;n)$ be the subfield corresponding to the inverse image of $S_k\rtimes B$ in this quotient, and let $\Pi(q,k;n)$ be its permutation character. For $k=0$ use $M(q,0;n)=A_n$. Both the map and the fixed-field subgroup commute with conjugation, so each field is stable under $c$. Multiplying $q$ by a rational unit modulo $p^m$ gives the same fixed fields for $k\le m$.

In the translation-character classification, $\Pi(q,m;n)$ contains the trivial translation characters from $\Pi_{\rm ab}$. Its other constituents have translation characters represented by a scalar multiple of $q$ at conductor at most $p^m$, with the Cartan stabilizer character trivial on its rational units. The difference $\Pi(q,m;n)-\Pi(q,m-1;n)$ isolates exactly the constituents of conductor $p^m$ in direction $[q]$. Every supported translation character of exact conductor $p^m$ has exactly one rational primitive projective direction. Thus, denoting by $\mathcal Q_{r,m}$ the primitive vectors modulo $p^m$ up to rational units,
\[
\Pi=\Pi_{\rm ab}+\sum_{m=1}^n\sum_{[q]\in\mathcal Q_{r,m}}
   \bigl(\Pi(q,m;n)-\Pi(q,m-1;n)\bigr).
\]
For $r=0$ the sums are empty. Every displayed difference is itself a character, with no trivial-translation constituent.

Applying Artin formalism to this identity gives the same equality with each character replaced by $b_{\rm an}$ of its field. It also gives the same equality with $b_{\rm alg}(F)=\operatorname{rank}E(F)/2$. For the latter statement use the representation $E(L_n)\otimes_\mathbb Z\mathbb Q$, whose subgroup invariants are $E(F)\otimes\mathbb Q$, and apply Frobenius reciprocity to each permutation character before dividing by two. Hence the difference between the analytic and algebraic ranks over $M_n$ decomposes into an abelian sector and exact-level differences in single-point fields. This removes the need to understand simultaneous division of several independent points in any individual nonabelian summand.

The abelian quotient $C/B$ is anticyclotomic, since $u\bar u\in B$. In the tower it has a finite group of order $p+1$ and a pro-$p$ part isomorphic to $\mathbb Z_p$. The theorem of Rohrlich and Jia shows that all but finitely many of the corresponding single-character Hecke twists have central order zero or one. These high-level orders are determined by their root numbers. The trivial twist appears exactly once in $\Pi_{\rm ab}$ and in $\Pi$, and disappears from every exact-level difference. Thus a comparison of growth or of the one-point increments alone does not determine the missing base-field order. A proof by this decomposition still needs an absolute comparison in the finite exceptional part or a relation that controls the base term. The [exact-level root-number calculation](kummer-division-root-numbers-57715.md) proves that each of the one-point factors has odd central order, matching the parity of its \(2^\infty\)-Selmer corank increment. [Rohrlich–Jia nonvanishing theorem](https://arxiv.org/html/2412.05867v1#S1)

## Which subfields are CM or totally real

There is an exact restriction on base changes that use the archimedean type of the field. For a finite Galois field $L/\mathbb Q$ with complex conjugation $c$, let $N_c$ be the normal subgroup generated by all $cgc^{-1}g^{-1}$. Then $L^{N_c}$ is the largest subfield in which complex conjugation acts centrally on the normal closure. More concretely, it contains every CM subfield and every totally real subfield. For a CM subfield, the intrinsic conjugation commutes with every embedding, so $c$ is central on the compositum of its conjugate fields. For a totally real subfield, $c$ fixes every conjugate field. Conversely $c$ is central in the Galois group of $L^{N_c}$. If its image there is nontrivial, this fixed field is CM and its fixed subfield under $c$ is the maximal totally real field in $L$. [Complex conjugation and CM fields](https://virtualmath1.stanford.edu/~conrad/DarmonCM/2011Notes/NTLS021512.pdf#page=5)

For the full CM Kummer group here, commutators of $c$ with translations give $iS^r$, since $2$ is a unit, and conjugation by the scalar $i$ gives $S^r$. They generate all translations. The commutator with $u\in C$ gives $\bar u/u$, and these fill the norm-one group. Thus $N_c=T\rtimes\ker(N:C\to B)$, since the quotient by this subgroup makes conjugation central. The fixed field is $K(\mu_{p^n})$, by the Cartan norm description of the cyclotomic determinant and the quadratic character of $K$. The maximal totally real fixed field is $K(\mu_{p^n})^+$. In particular all intermediate fields with genuine translation contributions fall outside these two field types. In the permutation decomposition, a constituent with nontrivial translation character stays outside the Artin characters factored through $\operatorname{Gal}(K(\mu_{p^n})/\mathbb Q)$.

There is a parallel assertion for every non-CM rational elliptic curve at a full-image auxiliary prime. Use the full affine group $T\rtimes\operatorname{GL}_2(S)$ and conjugate the affine action of $c$ to a zero-translation representative by the fixed-point identity. In an eigenbasis the linear part is $\operatorname{diag}(1,-1)$. Its commutators with translations contain the entire negative line in every coordinate, and conjugation by a matrix swapping the lines then generates all translations. Its commutators with the upper and lower elementary unipotents yield those same elementary subgroups, since multiplication by $-2$ on the entry is bijective. These generate $\operatorname{SL}_2(S)$ over the local ring $S$. Conversely the quotient by the translations and $\operatorname{SL}_2(S)$ is the abelian determinant group, so $N_c$ is exactly this kernel. Thus every CM or totally real subfield in the non-CM Kummer extension lies in $\mathbb Q(\mu_{p^n})$, with maximal totally real subfield $\mathbb Q(\mu_{p^n})^+$. Results that require a CM or totally real base field cannot directly reach the nontrivial translation constituents through intermediate fields in these towers. [Elementary generation over local rings](https://algebra.ugent.be/~tdemedts/files/8523920.pdf#page=29)
