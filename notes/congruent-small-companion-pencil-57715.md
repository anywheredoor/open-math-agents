# Exact order in mixed ordinary directions at 13 and 29 over the small companion field

Let $E=E_{57715}$ and $F=\mathbb Q(\sqrt{-11543})$. At $p=13$ and $29$, the ordinary Selmer characteristic element over the cyclotomic–anticyclotomic plane has a leading term proportional to $U^3(U^2-\lambda_p V^2)$ with $\lambda_p$ a nonsquare unit. Thus every $\mathbb Z_p$ direction with nonzero cyclotomic component has characteristic order five. In the directions with unit cyclotomic component, every layer has rank five and trivial $p$-primary Tate–Shafarevich group. Every nontrivial complex twist in those directions is nonzero at the center. The original complex order remains three or five over $F$. [Rank-five basis and rational companion](congruent-small-companion-field-57715.md)

## Base arithmetic and the rank-one cyclotomic factor

The curve $E^D$ is $E_5$, with generator $P=(25/4,75/8)$ and exact analytic rank one by the directed derivative enclosure. The field $F$ splits at both ordinary primes. The reduction traces of $E$ and $E_5$ agree and are $-6$ and $-10$, so the ordinary unit roots have inverses $2$ and $26$ in the respective residue fields.

The exact level-32 modular-symbol recurrence can be applied directly to the twist by $5$. The sums at conductor $p$ vanish and the primitive level-$p^2$ buckets give raw linear terms $12\bmod13$ and $25\bmod29$. With the total-real-period normalization, divide the raw symbols by eight and multiply by the square of the inverse ordinary root. The resulting linear residues are $6\bmod13$ and $10\bmod29$. Thus the cyclotomic $p$-adic functions of $E_5$ have exact order one and unit leading coefficient. In these normalizations the product of the two rational cyclotomic functions has order five and leading residues $11\bmod13$ and $1\bmod29$; the target factors of order four have unit leading residues $4$ and $3$, respectively. [Integer modular symbols](../congruent_cyclotomic_jet.c) · [Lean checks on the buckets](../CongruentSmallCompanionPencil.lean) · [Target at 13](congruent-cyclotomic-jet-57715.md) · [Target at 29](congruent-sha-57715-p29.md)

The cyclotomic height of $P$ is a unit at both primes by the calculation below. Rubin's ordinary main conjecture and the cyclotomic leading-term formula give trivial $p$-primary Tate–Shafarevich group for $E_5$ at these primes: the leading coefficient and regulator are units, the ordinary Euler factors are nonanomalous, and the torsion and Tamagawa factors are prime to $p$. Its Tate–Shafarevich group is finite by the analytic rank-one theorem. The base curve $E$ already has trivial $p$-primary group at both primes by the target calculations. The degree-four isogeny of the quadratic base change therefore gives $\Sha(E/F)[p^\infty]=0$ independently of the recent full rank-one CM formula. [Cyclotomic leading-term formula](https://www.numdam.org/item/AST_2006__310__R1_0.pdf#page=33)

## The two first-height pencils

Use the four rational generators and the transported point $Q$ from $P$. This is an integral basis of $E(F)$ modulo torsion, hence also a $\mathbb Z_p$-basis. Normalize the cyclotomic height over $F$ by half the norm height, so its two blocks are the rational cyclotomic height matrix $H$ of $E$ and the cyclotomic self-height $h_-$ of $P$ on $E_5$. For the anticyclotomic form, use the logarithmic reciprocity difference at the two primes over $p$ with the square root of $-11543$ congruent to $1$ at $13$ and $12$ at $29$. These choices only change the two augmentation coordinates by units. Galois symmetry makes the cross terms zero for the cyclotomic form and makes both diagonal blocks zero for the anticyclotomic form. Let $v$ denote the anticyclotomic cross-height row. [Cyclotomic and anticyclotomic normalizations](https://williamstein.org/papers/pheight/pheight.pdf#page=11)

The class number of $F$ is $100$, so principalizing the denominator ideals and dividing by the class number are valid at either prime. Multiplication by $20$ takes all points used in the local height calculation to the formal groups and clears the rational finite component orders. The two good reduction groups have order $20$ and $40$ and each contains full $2$-torsion, so their exponents divide $20$. The directed calculation of the logarithms and denominator ideals gives the following residues modulo $p^2$:

| $p$ | $\det H$ | $v$ | $h_-$ | $vH^{-1}v^{\mathsf T}$ | $\lambda_p=vH^{-1}v^{\mathsf T}/h_-$ |
|---|---:|---|---:|---:|---:|
| $13$ | $57$ | $(39,57,63,106)$ | $129$ | $85$ | $19$ |
| $29$ | $49$ | $(233,38,772,235)$ | $23$ | $322$ | $14$ |

The reductions of $\lambda_p$ are $6$ and $14$, both nonsquares in the respective residue fields. The mod-$13^2$ row agrees with the earlier trace calculation. The $29$ row and both contractions are checked against the corresponding height matrices. [Exact replay](../heegner_small_companion_pencil.py) · [Lean modular contractions](../CongruentSmallCompanionPencil.lean) · [Denominator ideal method](congruent-heegner-cross-heights-57715.md)

## Order five in all directions with a cyclotomic component

The ordinary Selmer complex over $\Lambda=\mathbb Z_p[[U,V]]$ has a two-term free model of size five with zero differential at augmentation. For this control statement, the base $p$-primary Tate–Shafarevich group and all residual global invariants are zero, the local Tamagawa factors are units, and the unramified ordinary quotients have Frobenius different from one mod $p$ at the split primes. These same local conditions hold at finite layers: a possible unramified residue degree is a power of $p$ and does not change the residual ordinary character. The minimal model has size five because the augmentation cohomology is free of rank five in degree one and in its dual degree. The Bockstein gives the linear term using the two ordinary heights. This is the same derived control and first-height calculation as in the genus field, applied to the different quadratic base. [Ordinary control and presentation](congruent-heegner-two-variable-determinant-57715.md#first-and-second-height-pairings-in-the-determinant) · [Selmer complexes and the Bockstein height](https://www.numdam.org/item/AST_2006__310__R1_0.pdf)

The determinant $f(U,V)$ of that model has lowest homogeneous term
\[
\det(H)h_-\,U^3(U^2-\lambda_p V^2).
\]
Indeed the first matrix has diagonal blocks $UH,Uh_-$ and off-diagonal blocks $Vv^{\mathsf T},Vv$. For a primitive pair $(a,b)\in\mathbb Z_p^2$, specialize to $U=(1+T)^a-1$, $V=(1+T)^b-1$. The fifth coefficient is $\det(H)h_-a^3(a^2-\lambda_p b^2)$. If $a\ne0$, it is nonzero over $\mathbb Q_p$, and its valuation is
\[
3v_p(a)+2\min\{v_p(a),v_p(b)\}.
\]
This follows by the smaller term when the two valuations differ and by nonsquareness when they are equal. Thus the characteristic element in every such direction has exact order five, including tilted directions where $a$ is a nonzero multiple of $p$. If $a$ is a unit, the specialized presentation is $T$ times an invertible integral matrix. At degree $p^n$ it is therefore equivalent to $T I_5$ over $\mathbb Z_p[[T]]/((1+T)^{p^n}-1)$. Its second cohomology is $\mathbb Z_p^5$. Ordinary control and the five base points show that the rank stays five and the $p$-primary Tate–Shafarevich group stays zero in every such layer. [Lean nonsquare tests](../CongruentSmallCompanionPencil.lean)

## Complex nonvanishing for many finite characters

The first homogeneous term also suffices for any finite character whose cyclotomic order is at least its anticyclotomic order and whose cyclotomic component is nontrivial. At its specialization $(u,v)$, one has $v_p(u)\le v_p(v)$. If the valuations are equal, the ratio $u/v$ reduces to an element of $\mathbb F_p^\times$ in the totally ramified root-of-unity field, so the quadratic term does not cancel. All terms of total degree at least six have larger valuation. Thus
\[
v_p(f(u,v))=5v_p(u).
\]
In particular this applies to every nontrivial character of any one-variable direction with $a$ a unit.

To pass to complex values, put $M=F(i)$ with maximal real subfield $\mathbb Q(\sqrt{11543})$. Both primes split completely in $M$ and are prime to six times the real discriminant. The field $M(E[p])$ is abelian over $\mathbb Q(i)$ and has degree prime to $p$ there. Thus the integral CM main conjecture of Xu, Theorem 15.16, applies to the CM type induced from $\mathbb Q(i)$. The rank-one CM ordinary complex specializes by induction and Shapiro to the present plane, as in the genus-field comparison. Nonanomalous local Frobenius and the finite tame inertia away from $p$ give the same perfect two-term control for that specialization. Katz interpolation on the plane identifies nonzero evaluations with nonzero complex central values for these finite twists. The Gauss sums at the ramified primes are nonzero and the factors at the unramified ordinary primes are units. [Xu, Theorem 15.16 and Katz interpolation](https://arxiv.org/pdf/2410.13132v3#page=104) · [Plane specialization and interpolation details](congruent-heegner-two-variable-determinant-57715.md#complex-central-values-in-the-mixed-characters)

For a direction with unit cyclotomic component, this proves that every finite layer has the same complex analytic order as $E/F$, by Artin factorization. In the same Katz period normalization the relative leading quotient is a $p$-adic unit at every adjacent step. Indeed the new finite characters contribute total valuation five before removing the local Gauss factors, since each of the $\varphi(p^n)$ characters contributes $5/\varphi(p^n)$. The Gauss valuations cancel the relative discriminant exponent by inverse pairs and conductor–discriminant. The rank-five regulator grows by valuation five: the rational lattice inclusion has $p$-saturated image by constant rank and absence of $p$-torsion in the Galois $p$-extension. The remaining arithmetic factors are units. This cancels the full relative valuation and leaves the invariant complex leading factor undetermined. [Relative period and regulator calculation](congruent-heegner-two-variable-determinant-57715.md#relative-complex-bsd-quotient-at-13)

Thus these towers retain exact arithmetic rank five, trivial $p$-primary Tate–Shafarevich group and complex order three or five. Their exact $p$-adic leading order does not yet give the two extra orders of complex vanishing that distinguish the two cases for $E/F$, or equivalently $L''(E_{57715},1)=0$ over $\mathbb Q$.

The [tilted direction calculation](congruent-small-companion-tilted-57715.md) proves finiteness of the mixed exceptions on the whole plane and reduces their analysis to an anticyclotomic normal derivative.
