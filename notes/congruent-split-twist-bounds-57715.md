# Selmer lower bounds and exact relative BSD factors for split quadratic twists

Let $E=E_{57715}:y^2=x^3-57715^2x$. An imaginary quadratic discriminant $D$ that splits all the bad primes of $E$ gives a pure $2$-Selmer dimension of at least $7-2s$ for its twist, where $s$ is the number of primes dividing $D$. The bound is sharp for $s=1,2,3$. In the explicit rank-five family with $s=3$ the arithmetic factor in the leading coefficient formula is exactly the product of the two rational arithmetic factors, including its power of two. [Rank-four rational descent](congruent-rank-four-57715.md) · [Rank-five fields](congruent-quadratic-rank-five-57715.md)

## The split twist lower bound

Let $F=\mathbb Q(\sqrt D)$, $A=E\times E^D$ and $B=\operatorname{Res}_{F/\mathbb Q}E$. Write $r=\operatorname{rank}E(\mathbb Q)=4$ and $t=\operatorname{rank}E^D(\mathbb Q)$. The addition isogeny $\phi:A\to B$ and the norm–antinorm dual $\hat\phi$ have rational kernels of order four. Their compositions are multiplication by two. Use the following exponents:
\[
2^u=[B(\mathbb Q):\phi A(\mathbb Q)],\quad
2^v=[A(\mathbb Q):\hat\phi B(\mathbb Q)],\quad
2^x=|\Sha(A)[\phi]|,\quad 2^y=|\Sha(B)[\hat\phi]|.
\]
The indices are powers of two by the two compositions. The two isogeny kernels on Tate–Shafarevich groups are finite subgroups of the corresponding $2$-torsion, so these quantities are defined independently of finiteness of the full groups. As in the rank-five case, $\ker(\phi)\cap\hat\phi B(\mathbb Q)=0$. Therefore $|B(\mathbb Q)/2B(\mathbb Q)|=2^{u+v}/4$, and the rank and full rational $2$-torsion give
\[
u+v=r+t+4.
\]

Because $2$ splits, $D$ is odd and every ramified prime is a good odd prime for $E$. Each contributes norm index four, and the complex place gives norm index two over the real place. At every other place the norm is surjective. The local terms $|E(\mathbb Q_v)/2E(\mathbb Q_v)|/4$ contribute product one, so $c(\phi)=2^{-(2s+1)}$. The two rational kernel factors in the Selmer-ratio formula cancel, yielding
\[
v+y=2s+1+u+x.
\]
At any ramified prime the local addition isogeny is surjective, since the norm image is $2E(\mathbb Q_p)$. Hence the global antinorm classes in $E^D(\mathbb Q)/2$ are locally divisible by two there. The rational torsion classes have independent valuation pairs $(0,1),(1,1)$ in the full descent of the twist, exactly as in the seed case. Thus $u\le t$. Finally $x\le a$, where $a=\dim_{\mathbb F_2}\Sha(E^D)[2]$, since $\Sha(E/\mathbb Q)[2]=0$. [Isogeny Selmer ratio, Proposition 2.1](https://lemkeoliver.github.io/papers/22-ShaElements.pdf#page=5) · [Local norm and torsion calculations](congruent-quadratic-rank-five-57715.md#exact-2-primary-descent-over-the-quadratic-field)

Combining these identities gives
\[
\boxed{\dim \operatorname{Sel}_2(E^D)/E^D(\mathbb Q)[2]=t+a\ \ge\ r+3-2s=7-2s.}
\]
The exact Monsky replay attains the bound at $D=-1279$ with dimension five, at $D=-591,-671,-871$ with dimension three, and at $D=-1599$ with dimension one. In particular, a split twist with one or two ramified primes can have algebraic rank one only with nontrivial $2$-torsion in its Tate–Shafarevich group. This explains why the explicit rank-one family with zero $2$-primary group uses at least three ramified primes. [Exact finite replay](../congruent_quadratic_rank_five.py) · [Lean index inequality](../CongruentSplitTwistBounds.lean)

If equality holds, the equations give $u=t$, $x=a$, and $y=0$. Thus the norm–antinorm map embeds $\Sha(E/F)[2^\infty]$ into $X=\Sha(E^D)[2^\infty]$, and the addition map on $X$ has kernel $X[2]$. If $X$ is finite, adjointness for the perfect Cassels–Tate pairings shows that the image of the embedding is $2X$: it contains $2X$ by composition and is contained in the annihilator of $X[2]$, which is $2X$. The whole $2$-primary group over $F$ is then identified with $2X$. [Cassels–Tate functoriality and isogeny invariance](https://math.stanford.edu/~conrad/BSDseminar/Notes/L6.pdf#page=3)

## Exact periods and regulators

Let $\mathcal B(E/K)=\Omega_{E/K}\operatorname{Reg}_{E/K}\prod_v c_v(E/K)/|E(K)_{\mathrm{tors}}|^2$ be the arithmetic factor with the Tate–Shafarevich order removed. Here the period includes $|\Delta_K|^{-1/2}$, and the number-field regulator uses heights relative to $K$.

The torsion is exactly the rational group of order four over every $F$ considered here. At $3$ the target has good reduction and its reduction has order four over $\mathbb F_3$ and sixteen over $\mathbb F_9$. At $13$ the corresponding orders are twenty and one hundred sixty. Prime-to-residue-characteristic reduction therefore excludes odd torsion in a quadratic field. At the split prime $2$ none of the three local nonzero two-torsion points lies in $2E(\mathbb Q_2)$: the descent pairs $(-1,d),(d,2d),(-d,2)$ have a nonsquare second entry, using $d\equiv3\pmod8$ and the odd valuations of $2d$ and $2$. Thus there is no torsion of order four. The same torsion count holds for both rational factors by inclusion over $F$. It follows that the index of the free lattice spanned by the two rational factors is exactly $2^u$. Its two eigenspaces are orthogonal for the canonical height, and relative heights over $F$ are twice absolute heights. Hence
\[
\frac{\operatorname{Reg}_{E/F}}{\operatorname{Reg}_{E/\mathbb Q}\operatorname{Reg}_{E^D/\mathbb Q}}
=2^{r+t-2u}.
\]
[Exact good-prime traces](../CongruentQuadraticHeightMeans.lean)

The invariant differential $\omega=dx/(2y)$ is minimal on all three short models. Valuations of the rational discriminants are below twelve; over $F$ the bad primes split and good reduction persists. The CM lattice of $E$ for $\omega$ is $b\mathbb Z[i]$ for a real $b>0$. Indeed it is homothetic to $\mathbb Z[i]$, and conjugation fixes all its two-torsion. The latter rules out a square lattice rotated through $\pi/4$, because conjugation would then exchange the two basis vectors modulo two. The total real period is $2b$. The normalized complex measure is $i\omega\wedge\bar\omega$, so the complex period is $2b^2$. The positive twist parameter is $d|D|$, and its real period is $2b/\sqrt{|D|}$. Thus
\[
\frac{\Omega_{E/F}}{\Omega_{E/\mathbb Q}\Omega_{E^D/\mathbb Q}}=\frac12.
\]
[Period convention](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/55DA86A9A4F886FFB32267F6E0DA0E1B/S0010437X15007423a.pdf#page=8)

The Tamagawa product for $E/F$ is the square of the rational product for $E$. The twist has the same local factors at the original bad primes, and split $I_0^*$ of Tamagawa number four at each of the $s$ odd primes dividing $D$. For an odd parameter $n$, the model at $2$ has type III and Tamagawa number two. Translate the singular point by $x=X+1$. The new $a_6=1-n^2$ is divisible by eight and $b_8=12(1-n^2)-(3-n^2)^2$ is four modulo eight. The latter is the type III test of Tate's algorithm after excluding type II. At each odd prime dividing $n$, the residual cubic for the $I_0^*$ test is $T(T-n/p)(T+n/p)$ with distinct roots. [Tate algorithm and local types](https://academic.oup.com/qjmath/article/72/4/1517/6382235) · [Lean congruence check at $2$](../CongruentSplitTwistBounds.lean)

Combining the period, regulator, Tamagawa and torsion ratios gives
\[
\frac{\mathcal B(E/F)}{\mathcal B(E/\mathbb Q)\mathcal B(E^D/\mathbb Q)}
=2^{r+t+3-2u-2s}.
\]
On the explicit rank-five family $s=3,t=1,u=1$, the ratio is exactly one. In this case the rational arithmetic factors are $2^5\Omega_E\operatorname{Reg}_E$ and $2^{11}\Omega_{E^D}\operatorname{Reg}_{E^D}$, and the base-change factor is $2^{16}\Omega_E\Omega_{E^D}\operatorname{Reg}_E\operatorname{Reg}_{E^D}$. [Lean factor check](../CongruentSplitTwistBounds.lean)

## What the rank-one CM formula transfers

Use $L^*(E/K,1)$ for the first nonzero Taylor coefficient at the actual analytic order and set $Q_K=L^*(E/K,1)/\mathcal B(E/K)$. For each rank-five field, the exact arithmetic factors and Artin factorization give $Q_F=Q_{\mathbb Q}(E)Q_{\mathbb Q}(E^D)$. The November 2026 preprint of Wan, Xiang and Xu states the full rank-one CM formula. Applying its Theorem 1.1 to the certified simple zero of the twist identifies $Q_{\mathbb Q}(E^D)$ with $|\Sha(E^D/\mathbb Q)|$. At odd primes the degree-four isogeny identifies the full primary Tate–Shafarevich groups, and all three $2$-primary groups vanish in this family. Thus finiteness of $\Sha(E/F)$ and $\Sha(E/\mathbb Q)$ are equivalent, with normalized leading coefficient defects equal whenever finite. The relative identity before substituting the twist's Tate–Shafarevich order is independent of the rank-one preprint. [Wan–Xiang–Xu, Theorem 1.1](https://arxiv.org/abs/2611.29641)

At $2$, the target shares the local curve with the rank-one curve $E_5$, since $-57715/5$ is a square in $\mathbb Q_2$. The preprint's transfer theorem also requires both complex analytic orders to be one. Its comparison in §4.4 uses a nonzero rank-one Heegner point and expresses the test-vector points as multiples of one generator. The exact relative calculation leaves $Q_{\mathbb Q}(E)$ as the common factor, and the analytic order of that factor remains two or four. [Transfer theorem and analytic comparison](https://arxiv.org/pdf/2611.29641#page=2)

## A denominator criterion over the explicit seed field

Take $D=-1599$, $n=92286285$, and $F=\mathbb Q(\sqrt D)$. The arithmetic factor for the rational target is greater than $400$, since $\Omega_E>1/50$ and $\operatorname{Reg}_E>699$. If its analytic order were two, the directed bound $|L''(E,1)|<10^{-20}$ would give
\[
0<|Q_{\mathbb Q}(E)|<\frac{1}{8\cdot10^{22}}.
\]
The twist has a simple zero and $L'(E_n,1)>0$. With $\alpha_n=2\pi/\sqrt{32n^2}>1/n$, the folded Mellin bound $|G(t)|\le2\alpha_n^{-1}e^{-t}$ on $t\ge0$ gives $L'(E_n,1)\le4/\alpha_n<4n$. Its real period is bigger than $4/\sqrt n$, by integrating $x^{-3/2}$ as a strict lower bound for $(x^3-x)^{-1/2}$ on $x>1$ and taking both real components. Its generator has regulator greater than one in the same height convention as for $E$. Indeed, after translating by two-torsion, write the scaled coordinate $x/n=a/b>1$ in lowest terms. Then $ab(a^2-b^2)=n z^2$ for a nonzero integer $z$, so $a^4>n>4^4$. The scaled duplication bound gives $h\ge\log a-\log4/4>1$. Consequently $\mathcal B(E^D/\mathbb Q)>2^{11}\cdot4/10000>4/5$ and $Q_{\mathbb Q}(E^D)<5\cdot10^8$. [Saturated real regulator and scaled height estimate](congruent-height-pencil-57715.md) · [Directed second-derivative replay](../mellin_congruent_57715.py)

By the relative identity, analytic order three over $F$ would force $0<|Q_F|<10^{-14}$. Thus establishing that the actual leading quotient $Q_F$ is rational with reduced denominator at most $10^{14}$ would suffice for exact rank equality over the rational base. The bound uses the certified rank-one twist and the elementary Mellin and height inequalities, independently of its full strong BSD formula. Rationality or a denominator bound for this rank-five base-change quotient remains unproved. [Lean numerical inequality](../CongruentSplitTwistBounds.lean)

The alternate field $\mathbb Q(\sqrt{-11543})$ permits the smaller rank-one companion $E_5$. It has an explicit full basis, trivial $2$-primary Tate–Shafarevich group, and a denominator threshold $5\cdot10^{22}$ from the same relative comparison. [Small companion and the ramified local factors](congruent-small-companion-field-57715.md)
