# Explicit rank-five fields with trivial 2-primary Tate–Shafarevich group

For $E=E_{57715}:y^2=x^3-57715^2x$, there is a prime progression of imaginary quadratic fields $F$ with exact Mordell–Weil rank five and $\Sha(E/F)[2^\infty]=0$. The first certificate uses $F=\mathbb Q(\sqrt{-1599})$ and uses finite genus computations in place of a numerical derivative or a rank-one $2$-converse. For each field in the progression, the analytic order is three if $L''(E,1)\ne0$ and five otherwise. [Rank and central order at the rational base](congruent-rank-four-57715.md) · [Earlier quadratic height means](congruent-quadratic-height-means-57715.md)

## Genus certificate for a simple central zero

Put $D=-1599=-3\cdot13\cdot41$ and $n=57715\cdot|D|=92286285\equiv5\pmod8$. All the bad primes of $E$ split in $\mathbb Q(\sqrt D)$. The quadratic twist of $E$ by $D$ is isomorphic to $E_n:y^2=x^3-n^2x$. Let $g(b)=\#2\operatorname{Cl}(\mathbb Q(\sqrt{-b}))$. For $n\equiv5\pmod8$, Theorem 1.4 of Tian, Yuan and Zhang implies that $E_n$ has analytic rank one if the sum
\[
\sum_{n=b_0\cdots b_k\,; b_i\equiv1\ (8)\ (i>0)}\ \prod_{i=0}^k g(b_i)
\]
is odd. The factors are all greater than one and counted as unordered partitions of the prime factors. In particular the one-block partition contributes $g(n)$. [Tian–Yuan–Zhang, Theorem 1.4](https://archive.ymsc.tsinghua.edu.cn/pacm_download/355/9144-cn.pdf#page=3)

For each divisor $b$ of $n$, write the fundamental discriminant of $\mathbb Q(\sqrt{-b})$ as a product of its signed odd prime discriminants and, when $b\equiv1\pmod4$, the factor $-4$. By Rédei's criterion, $g(b)$ is odd precisely when there is no nontrivial split of these prime discriminants into two products $D_1,D_2$ for which each prime dividing one product splits in the other. The finite replay checks these splits using Legendre symbols at odd primes and the quadratic symbol at $2$. [Rédei criterion in Fouvry–Klüners, Proposition 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n3-p13-p.pdf)

The only divisors greater than one that are $1\bmod8$ and have odd $g$ are
\[
105,\quad273,\quad10185,\quad26481,\quad73185,\quad190281.
\]
They all contain $3$ and $7$, so at most one can appear after the distinguished first block. The one-block term survives. The complementary divisor has odd $g$ in exactly the four cases $10185,26481,73185,190281$. Thus the parity is $1+4\equiv1\pmod2$, and the twist has exact analytic rank one. The binary Monsky matrix has rank $13$ on $14$ coordinates, giving pure $2$-Selmer dimension one. The rank-one theorem of Gross–Zagier and Kolyvagin gives arithmetic rank one, so $\Sha(E_n/\mathbb Q)[2]=0$. [Finite genus and Selmer replay](../congruent_quadratic_rank_five.py) · [Lean genus checks](../CongruentQuadraticRankFive.lean)

## The full family specified by local symbols

Replace $41$ by any prime $q$ satisfying $q\equiv1\pmod8$ and
\[
\left(\left(\frac q3\right),\left(\frac q5\right),\left(\frac q7\right),
\left(\frac q{13}\right),\left(\frac q{17}\right),\left(\frac q{97}\right)\right)
=(-1,+1,-1,-1,-1,-1).
\]
The Chinese remainder theorem gives density $1/256$ among primes, including for example the residue class $41$ modulo $18007080$. Quadratic reciprocity and the fixed residue modulo $8$ preserve every signed prime-discriminant symbol in the genus computation. They also preserve the entire Monsky matrix with the labels ordered as in the seed case. Each $D_q=-39q$ is negative fundamental, splits the bad primes of $E$, and makes $E^{D_q}$ have exact analytic and arithmetic rank one and trivial $2$-primary Tate–Shafarevich group. Write $F_q=\mathbb Q(\sqrt{D_q})$. The rank of $E(F_q)$ is then exactly $4+1=5$ by the two quadratic eigenspaces.

## Exact 2-primary descent over the quadratic field

Set $F=F_q$, $A=E\times E^{D_q}$ and $B=\operatorname{Res}_{F/\mathbb Q}E$. The isogeny $\phi:A\to B$ is addition after identifying the second factor with the anti-invariant points. Its dual $\hat\phi$ under the natural principal polarizations sends a point to its norm and antinorm. After base change to $F$, their common matrix is $\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, so both compositions are multiplication by two. Both rational kernels have order four. Shapiro identifies $\Sha(B/\mathbb Q)$ with $\Sha(E/F)$. The two rational factors of $A$ have trivial $2$-primary Tate–Shafarevich groups, so $\hat\phi$ kills the $2$-primary group of $B$, and this group is killed by two.

The local cokernel of $\phi$ at a place $v$ identifies under the norm with $N E(F_v)/2E(\mathbb Q_v)$, using $F_v=F\otimes\mathbb Q_v$. Its size is $|E(\mathbb Q_v)/2E(\mathbb Q_v)|$ divided by the norm index. At each of the three ramified odd primes $3,13,q$, the target curve has good reduction and the norm image is exactly $2E(\mathbb Q_v)$. Indeed the residue extension is trivial and the norm reduces to multiplication by two, which is surjective on the formal subgroup at an odd prime. The norm index there is four. At every good unramified finite prime the norm is surjective, because the finite-field norm is surjective and the formal subgroup offers no obstruction at an odd prime. All bad primes, including $2$, split. At the real place the norm image is the identity component, of index two. This gives total norm index $4^3\cdot2=128$. The factors $|E(\mathbb Q_v)/2E(\mathbb Q_v)|/4$ in the local Selmer ratios are one at odd finite primes, two at $2$, and one half at infinity. Thus $c(\phi)=1/128$. [Global isogeny Selmer-ratio formula, Proposition 2.1](https://lemkeoliver.github.io/papers/22-ShaElements.pdf#page=5)

Let $i=[B(\mathbb Q):\phi A(\mathbb Q)]$ and $j=[A(\mathbb Q):\hat\phi B(\mathbb Q)]$. The $\phi$-Selmer size is $i$ since the corresponding Tate–Shafarevich group of $A$ vanishes. The dual Selmer size is $j\,|\Sha(E/F)[2]|$. As the rational kernel factors cancel, the ratio formula gives
\[
j\,|\Sha(E/F)[2]|=128i.
\]
There is no nonzero element in $\ker(\phi)\cap\hat\phi B(\mathbb Q)$. If the norm and antinorm of a point are the same nonzero two-torsion point, their sum makes the point itself two-torsion, and every two-torsion point of $E$ is rational and has zero norm and antinorm. Hence $|B(\mathbb Q)/2B(\mathbb Q)|=ij/4$. Its size is $2^5\cdot4=128$, so $ij=512$.

To bound $i$, use the antinorm to identify the quotient with its image in $E^{D_q}(\mathbb Q)/2E^{D_q}(\mathbb Q)$, which has dimension three. At any one of the ramified odd primes the local cokernel of $\phi$ is trivial by the norm calculation. Thus every class from the global quotient is locally divisible by two there. The two independent rational two-torsion classes of $E^{D_q}$ remain independent modulo two locally at such a prime. In the descent coordinates $(x,x+n)$ their classes are $(-1,n)$ and $(n,2n)$, and their valuations modulo two are $(0,1)$ and $(1,1)$ because $v(n)=1$. The local kernel on the three-dimensional group therefore has dimension at most one. We get $i\le2$, so the two index equations force $i=2$ and $|\Sha(E/F)[2]|=1$. Since the $2$-primary group was killed by two, it is trivial. The $2$-Selmer dimension over $F$ is exactly seven. [Lean verification of the index equations](../CongruentQuadraticRankFive.lean)

## Consequence for the complex rank comparison

Artin factorization and the certified simple zero of the twist give
\[
\operatorname{ord}_{s=1}L(E/F_q,s)=\operatorname{ord}_{s=1}L(E/\mathbb Q,s)+1.
\]
The rational order is two or four. Thus any proof of the analytic lower bound five in one of these explicit fields would prove exact vanishing of $L''(E,1)$. Conversely a nonzero second derivative would give a rank discrepancy of two in every field in the family, each with trivial $2$-primary Tate–Shafarevich group. The established rank-one theorem applies to the quadratic twist. The comparison still needed concerns the invariant rank-four factor.
