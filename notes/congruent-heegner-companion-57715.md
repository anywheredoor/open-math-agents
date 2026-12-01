# An explicit auxiliary Heegner field for the rank-four curve

Let $E=E_{57715}$, $D=-4825799$ and $F=\mathbb Q(\sqrt D)$. The field satisfies the Heegner hypothesis at the full conductor $32\cdot57715^2$ and splits at $13$ and $29$. The quadratic twist $E^D$ has an explicit Mordell–Weil generator and pure $2$-Selmer dimension one. Over $F$, the missing complex coefficient of $E$ becomes the third derivative of the Heegner base change. The mixed strict-relaxed Selmer complex over $F$ also has an explicit nondegenerate cyclotomic height restriction and has anticyclotomic determinant order at least six. [Lean descent and splitting checks](../CongruentRankFour57715.lean) · [Lean height determinants](../CongruentHeights57715.lean)

## The field and its rank-one companion

Here $-D=11\cdot37\cdot71\cdot167$ is squarefree and $D\equiv1\pmod8$. At $5,7,17,97,13,29$ the residues of $D$ are squares with respective nonzero square roots $1,1,5,40,3,2$. This proves the Heegner hypothesis including the prime $2$ and both ordinary splitting conditions. The class number of $F$ is $3560=2^3\cdot5\cdot89$. To replay the count, for $1\le a\le\lfloor\sqrt{|D|/3}\rfloor$ run over odd $b$ with $-a<b\le a$. Set $c=(b^2-D)/(4a)$ and count the integral values with $c\ge a$, taking $b\ge0$ if $a=c$. These are the reduced primitive form representatives. Consequently the relative class number of the biquadratic CM field $F(i)$ is prime to $13$ and $29$ by Kuroda's formula, since $\mathbb Q(i)$ has class number one. This supplies the class-number condition in the CM comparison of Calonge Fabregat. [Kuroda's class number formula](https://www.impan.pl/shop/publication/transaction/download/product/108152?download.pdf=#page=2) · [CM auxiliary-field hypotheses, §5.1](https://arxiv.org/html/2611.09192v1#S5.SS1)

The companion is $E^D\simeq E_m$ for $m=278520989285=57715(-D)\equiv5\pmod8$. The coprime scaled coordinate pair $(a,b)=(2516,679)$ satisfies $ab(a-b)(a+b)=36m$ and gives
\[
P'=\bigl(1032045374140,\;1009549365097183350\bigr)
\]
on $E_m$. At $3$ the reduction group has order four and at $13$ it has order twenty. These two reductions bound the torsion by four, so the full rational $2$-torsion accounts for it and $P'$ is nontorsion. For the ordered prime list $(5,7,17,97,11,37,71,167)$ the $16\times16$ Monsky matrix has rank $15$. The Lean certificate checks all Legendre-symbol entries, a left inverse for the first fifteen columns on fifteen selected rows, and a row expansion of the whole matrix. Thus the Mordell–Weil rank is exactly one and $\Sha(E_m)[2]=0$ by the usual $2$-Selmer exact sequence. In particular the full $2^\infty$-Selmer corank is one. Applying the pointwise $2$-converse for curves with rational two-torsion gives $\operatorname{ord}_{s=1}L(E^D,s)=1$ and finiteness of the companion's Tate–Shafarevich group. The rank-one analytic conclusion here uses that preprint. [Monsky matrix convention, §4.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/rankcongr.pdf#page=8) · [Pointwise 2-converse, statement in the introduction](https://github.com/openai/math/blob/main/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/build/sections/introduction.tex)

The explicit point generates modulo torsion. In the scaled coordinate $x/m=a/b$, use the duplication height bound
\[
\log\max(|a|,b)-\tfrac14\log4\ \le h(P)\ \le
\tfrac14\log a_1+\tfrac1{12}\log4,
\]
where $a_1\le (a^2+b^2)^2$ is the reduced numerator after doubling. This gives $h(P')<\log5032$. If the index of $P'$ were at least two, a generator would have scaled numerator and denominator of absolute value at most $(4\cdot5032)^{1/4}<12$. The curve equation then forces $167$ to divide one of $a,b,a-b,a+b$, all of absolute value less than $24$. None is zero for a nontorsion point. This is a contradiction. [Proof of the duplication bound](congruent-height-pencil-57715.md#real-height-and-saturation-at-every-prime)

## The first undecided complex Heegner derivative

Artin formalism gives $L(E/F,s)=L(E,s)L(E^D,s)$. Since $L(E,1)=L'(E,1)=0$ and $L'(E^D,1)\ne0$,
\[
L^{(3)}(E/F,1)=3L''(E,1)L'(E^D,1).
\]
The arithmetic rank over $F$ is five, with conjugation eigenspace ranks $(4,1)$. The analytic order over $F$ is three or five. The latter case is equivalent to the desired equality for $E$, because its fourth derivative is nonzero. The classical Heegner trace from the Hilbert class field is torsion by Gross–Zagier, since the first derivative of the base change vanishes. It is killed by two. Indeed $3$ and $13$ split in $F$ and give the same two reduction bounds as above, so $E(F)_{\rm tors}=E[2](\mathbb Q)$. The trace therefore gives exact bottom vanishing while the third complex derivative is the required comparison. [Gross–Zagier](https://math.bu.edu/people/svh/GZ1.pdf) · [Certified fourth derivative of the original curve](congruent-rank-four-57715.md#exact-central-value-and-the-remaining-derivative)

## Local logarithms and the mixed height restriction

Transport $P'$ to the minus eigenspace of $E(F)$ by the usual twist isomorphism. If $t$ is a chosen local square root of $D$, the pullback of $dx/(2y)$ is $t\,dx'/(2y')$. Write $\ell$ for the column of divided logarithms on the four rational generators and $\lambda_p$ for the divided logarithm on $P'$ before transport. The local equations for the kernels at the two places are $\ell^{\mathsf T}x\pm t\lambda_p y=0$, with $x\in\mathbb Z_p^4$ and $y\in\mathbb Z_p$. Both localizations are onto simultaneously, since $\ell_1$ and $\lambda_p$ are units and $2$ is a unit.

Using the rational exact addition routine on $E_m$, the multiples $20P'$ at $13$ and $40P'$ at $29$ yield the following data. The normalized cyclotomic self-height $h_p'$ uses the same rational convention as $H$ for the four original points. The unit in the second column is the normalized sigma input, congruent to $-x(Q)/(y(Q)\sqrt{\operatorname{den}(x(Q))})$ for the corresponding multiple $Q$. [Exact height routine](../congruent_heights_57715.py) · [Height normalization](congruent-restricted-heights-57715.md#the-extra-height-digit-at-13)

| $p$ | Sigma input modulo $p^3$ | $\lambda_p\bmod p^2$ | $h_p'\bmod p^2$ |
|---|---:|---:|---:|
| $13$ | $516$ | $94$ | $11$ |
| $29$ | $16160$ | $358$ | $247$ |

To reproduce the last two columns with the existing Python arithmetic, set the curve parameter of `congruent_heights_57715.py` to $m$, call `multiply` on the specified multiple and exact integer coordinates of $P'$, and call `local_height` with depth two. The function returns the normalized positive unit logarithm and the divided formal logarithm. Multiplying the first return value by $-2$ gives the self-height in the displayed convention.

The cyclotomic pairing over $F$ is block-diagonal on the two eigenspaces. After removing the common factor of two from base change, its matrix is $\operatorname{diag}(H,h_p')$. Both opposite local kernels project isomorphically onto the plus lattice using the unit $t\lambda_p$. In the projected bases their cyclotomic pairing is therefore
\[
B_c=H-\frac{h_p'}{D\lambda_p^2}\,\ell\ell^{\mathsf T}.
\]
The coefficient of the rank-one update is $73\bmod169$ and $679\bmod841$, respectively. Its determinant is $65\bmod169$ and $783\bmod841$, so the normalized determinant has valuation exactly one at each prime. In particular the cyclotomic restriction is nonsingular in characteristic zero despite the singularity of its residue. [Lean determinant arithmetic](../CongruentHeights57715.lean)

For the anticyclotomic pairing, conjugation forces the full matrix to have zero diagonal blocks. Let $v$ be its cross-height functional on the plus lattice, in the same generator convention. On the two opposite local kernels it is represented, up to overall sign, by
\[
B_a=\frac{v\ell^{\mathsf T}-\ell v^{\mathsf T}}{t\lambda_p}.
\]
This is alternating of rank at most two. The normalization of $v$ has no effect on that conclusion. To apply this to cohomology, start from the ordinary Selmer complex and remove the formal local line at one place. The localization triangle identifies the resulting base $H^1$ with that local kernel and its $H^2$ with the ordinary dual because the local map is onto. Replacing the removed line by the quotient local line at the opposite place adds a primitive vector whose base image in $H^2$ is the dual logarithm for that other place. This follows by Poitou–Tate duality. Cancelling that vector yields a minimal square presentation of size four for the mixed strict-relaxed complex, and Bockstein naturality makes its linear term $U B_c+V B_a$. The rank bound on $B_a$ therefore puts the anticyclotomic determinant in $(V^6)$, since after removing $V$ from each row at least two further factors of $V$ are necessary. The cyclotomic determinant has exact order four. These are algebraic statements about the local-condition complex. The surjective residual image required by Agboola–Castella's theorem fails for this CM curve, so their theorem does not identify this calculation with the BDP analytic leading term here. [Agboola–Castella, Hypotheses 3.1](https://web.math.ucsb.edu/~agboola/papers/BSD-BDP-web.pdf#page=13)

The full ordinary pencil also differs from the rank-two setting. With the common normalization above its determinant is
\[
U^3\det H\bigl(U^2h_p'-V^2v^{\mathsf T}H^{-1}vigr).
\]
This follows by a block determinant and extends the rank-two pencil calculation to the eigenspace ranks $(4,1)$. Hence in the ordinary Selmer characteristic generator the degree-five coefficient of $UV^4$ is zero. A comparison with the analytic two-variable series would carry this coefficient vanishing to the cyclotomic derivative in Howard’s formula. The first anticyclotomic height radical on the plus eigenspace contains the three-dimensional kernel of $v$, so the rank-two argument based on a unique line and its self-height requires a further step. [Rank-two pencil and Howard's formula, §5](https://arxiv.org/html/2611.09192v1#S5)

The four entries of $v$ are now known at both primes. They give rank two in each first anticyclotomic pairing and a lower bound of three for the augmentation order of the genuine Heegner class. The exact complex question for this field remains $L^{(3)}(E/F,1)=0$. [Cross-heights and the main-conjecture comparison](congruent-heegner-cross-heights-57715.md)
