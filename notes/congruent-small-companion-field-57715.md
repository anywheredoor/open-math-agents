# A rank-five field with the small rank-one companion $E_5$

Let $d=57715$, $E=E_d:y^2=x^3-d^2x$, $D=-11543=-7\cdot17\cdot97$ and $F=\mathbb Q(\sqrt D)$. The twist $E^D$ is $E_5:y^2=x^3-25x$. Over $F$ the target therefore has the small model of $E_5$, exact rank five, and trivial $2$-primary Tate–Shafarevich group. A rationality statement with reduced denominator at most $5\cdot10^{22}$ for the normalized leading quotient over this field would force $L''(E,1)=0$. This bound uses the directed derivative and elementary heights for $E_5$. [Previous relative arithmetic and denominator test](congruent-split-twist-bounds-57715.md)

## The rank-one rational companion

The normalized first completed derivative of $E_5$ lies in $(2.226,2.228)$ by directed quadrature. The root number is negative and the completion factor is one at the center, so this is also the enclosure for $L'(E_5,1)$. Gross–Zagier and Kolyvagin give exact rational rank one and finite Tate–Shafarevich group. The Monsky matrix is $\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$ because both $(2/5)$ and $(-2/5)$ are $-1$. Thus the pure $2$-Selmer dimension is one and $\Sha(E_5/\mathbb Q)[2^\infty]=0$. Artin decomposition gives arithmetic rank $4+1=5$ over $F$ and analytic order three or five. [Directed companion replay](../mellin_congruent_57715.py) · [Target rank and analytic alternatives](congruent-rank-four-57715.md)

The point $P=(25/4,75/8)$ lies on $E_5$. In the full $2$-descent coordinates $(x,x+5)$ its class is $(1,5)$. For $T_0=(0,0)$ and $T_+=(5,0)$ the classes are $(-1,5)$ and $(5,10)$. The point class is outside the span of the two torsion classes, so these three generate $E_5(\mathbb Q)/2E_5(\mathbb Q)$. [Lean point check and finite Kummer classes](../CongruentSmallCompanionField.lean)

## Addition and antinorm over the quadratic field

Use $A=E\times E_5$, $B=\operatorname{Res}_{F/\mathbb Q}E$, the addition isogeny $\phi:A\to B$, and its norm–antinorm dual $\hat\phi$. Both have rational kernel of order four and the two compositions are multiplication by two. The norm indices now include the inert prime $5$, whereas $7,17,97$ ramify and make the target good after base change.

At each of $7,17,97$, the local addition map is surjective. One can swap $E$ and $E_5$ since these are local quadratic twists of one another, with the same two summands over the quadratic extension. The curve $E_5$ is good at these odd ramified primes. Its norm from the extension is exactly twice its local group, since the residue extension is trivial and multiplication by two is invertible on the formal group. This proves the surjectivity and gives norm index four for $E$ by the local quotient formula. At $5$, $D$ is a nonsquare unit, so the extension is unramified quadratic. The component group of the split $I_0^*$ reduction of $E$ is a rational group of order four and exponent two. The norm on that component group is zero, and $2E(\mathbb Q_5)$ is the full identity subgroup because it has the same index four. The norm thus equals the identity subgroup, again of index four. At $2$ the extension splits. All other finite primes have surjective norm, and the real norm index is two. The local product is therefore $c(\phi)=1/512$. [Local quotient and global Selmer-ratio formulas](congruent-split-twist-bounds-57715.md#the-split-twist-lower-bound)

Let $i=[B(\mathbb Q):\phi A(\mathbb Q)]$. Antinorm embeds the quotient into $E_5(\mathbb Q)/2E_5(\mathbb Q)$. Its image must be locally divisible by two at both $7$ and $17$, by the local surjectivity. At $17$, $-1$ and $2$ are squares and $5$ is a nonsquare. On the three basis classes the two local squareclass bits are $(0,1),(0,1),(1,1)$, respectively. The only possible nonzero image is thus $P+T_0$, with class $(-1,1)$. At $7$ the class $-1$ is a nonsquare, so this class is excluded. Hence $i=1$. [Lean exclusion of every nonzero antinorm class](../CongruentSmallCompanionField.lean)

The torsion of $E(F)$ has order four by the same good-reduction counts at $3$ and $13$ and the split $2$-adic test used earlier. The intersection $\ker(\phi)\cap\hat\phi B(\mathbb Q)$ is trivial, as norm and antinorm equal to the same two-torsion point would make the original point two-torsion and rational. Therefore $ij=4\,|B(\mathbb Q)/2B(\mathbb Q)|=512$ for $j=[A(\mathbb Q):\hat\phi B(\mathbb Q)]$. Both rational factors of $A$ have trivial $2$-primary Tate–Shafarevich group. As a result $\Sha(B)[2^\infty]$ is killed by two and is exactly the kernel of $\hat\phi$ on Tate–Shafarevich groups. The two isogeny Selmer groups have orders $i$ and $j|\Sha(E/F)[2]|$, respectively. Their ratio implies $j|\Sha(E/F)[2]|=512i$. We obtain $j=512$ and $\Sha(E/F)[2^\infty]=0$. [Lean index equations](../CongruentSmallCompanionField.lean)

## Exact arithmetic factor and a larger denominator threshold

Let $\mathcal B$ be the BSD arithmetic factor without the Tate–Shafarevich order, and $Q$ the actual first nonzero Taylor coefficient divided by $\mathcal B$. The product of Tamagawa numbers over $F$ is $2^2\cdot4=16$. This uses the model $E_5$ over $F$, with two places above $2$ of Tamagawa number two, and the inert place above $5$ of Tamagawa number four. The two rational products are $512$ and $8$. Their ratio with the field product is $1/256$. The relative regulator factor is $2^5=32$, since the free lattice index is one and relative heights are twice absolute heights. The torsion ratio is $16$. The period ratio is $1/2$: if the $E_5$ square lattice has real primitive length $b_5$, its complex period over $F$ is $2b_5^2/\sqrt{|D|}$, while the two total real periods are $2b_5$ and $2b_5/\sqrt{|D|}$. The model $E_5$ is minimal after base change, since the only bad primes of $E_5$ are split or unramified. Both twist scalings and all four ratios therefore give
\[
\mathcal B(E/F)=\mathcal B(E/\mathbb Q)\mathcal B(E_5/\mathbb Q),\qquad
Q_F(E)=Q_{\mathbb Q}(E)Q_{\mathbb Q}(E_5).
\]
[Period and regulator conventions](congruent-split-twist-bounds-57715.md#exact-periods-and-regulators) · [Lean product check](../CongruentSmallCompanionField.lean)

For a nontorsion point of $E_5$, translate by $T_0$ to put $x/5=a/b>1$. In the scaled duplication formula, the first reduced numerator is $(a^2+b^2)^2$ or $(a^2+b^2)^2/4$ according to parity. In both cases it is at least $25$. Thus every such point has height greater than $3/4$. For $P$ the first numerator is $1681$, and the first-step error bound gives $\log(1681)/4\le h(P)\le \log(1681)/4+\log4/12$. In particular $7/4<h(P)<3$. As doubling or a larger multiple of a generator would have height greater than $3$, $P$ generates the free rank-one group. The period of $E_5$ exceeds $4/\sqrt5>8/5$. Consequently $\mathcal B(E_5/\mathbb Q)=\Omega_5 h(P)/2>7/5$ and the derivative enclosure gives
\[
0<Q_{\mathbb Q}(E_5)<\frac{2.228}{7/5}<\frac85.
\]
[Scaled height estimates](congruent-height-pencil-57715.md#real-height-and-saturation-at-every-prime) · [Lean elementary constants](../CongruentSmallCompanionField.lean)

The twist map $E_5\to E$ over $F$ sends $(x,y)$ to $(Dx,D\sqrt D\,y)$. Thus the four saturated rational generators of $E$ together with
\[
\left(-\frac{288575}{4},\ -\frac{865725}{8}\sqrt{-11543}\right)
\]
give a full basis of $E(F)$ modulo torsion. The free lattice index is one by the antinorm computation. [Lean check of the transferred point](../CongruentSmallCompanionField.lean)

If $E$ has analytic order two, the directed bound on $L''$ and $\mathcal B(E/\mathbb Q)>400$ give $0<|Q_{\mathbb Q}(E)|<1/(8\cdot10^{22})$. Combining it with the exact relative factorization and the upper bound for $Q_{\mathbb Q}(E_5)$ gives
\[
0<|Q_F(E)|<\frac{1}{5\cdot10^{22}}.
\]
Any nonzero rational number with reduced denominator at most $5\cdot10^{22}$ has absolute value at least this threshold. Such a rationality and denominator statement for $Q_F(E)$ would therefore exclude analytic order two over $\mathbb Q$ and order three over $F$. This criterion uses neither the rank-one full BSD formula nor any bound for the order of $\Sha(E_5)$.

Using Theorem 1.1 of the November preprint of Wan, Xiang and Xu gives an additional simplification: the integer $|\Sha(E_5/\mathbb Q)|=Q_{\mathbb Q}(E_5)$ lies strictly between zero and two, so it equals one. In that case $Q_F(E)=Q_{\mathbb Q}(E)$, and the degree-four isogeny and the vanishing $2$-parts give $\Sha(E/F)\cong\Sha(E/\mathbb Q)$. The absolute arithmetic quotient of the rank-four factor and its rationality are still unresolved. [Rank-one CM formula](https://arxiv.org/abs/2611.29641)

The ordinary two-variable height calculations at $13$ and $29$ use the full basis above. They give exact characteristic order five in every direction with a nonzero cyclotomic component, and trivial primary Tate–Shafarevich groups in the finite layers with unit cyclotomic component. [Mixed directions and fixed-weight nonvanishing](congruent-small-companion-pencil-57715.md)
