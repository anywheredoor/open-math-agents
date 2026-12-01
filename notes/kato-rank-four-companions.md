# Explicit triple products for the two rank-four curves

The curves $E:y^2+xy=x^3-x^2-79x+289$ of conductor $234446$ and $E_{57715}:y^2=x^3-57715^2x$ have algebraic rank four. Both have root number $+1$, exact central value zero, and a certified nonzero fourth derivative. Their remaining weak BSD test is exact vanishing of the second derivative. This note chooses explicit auxiliary forms for known generalised Kato constructions. The three other central factors are nonzero, so the complex triple-product second derivative detects precisely the original second derivative. [Non-CM analytic certificate](mellin-independent-quadrature.md) · [CM rank and analytic certificates](congruent-rank-four-57715.md)

## Non-CM case at 11

Use $F=\mathbb Q(\sqrt{-39})$. The reduced primitive positive forms of discriminant $-39$ are $(1,1,10)$, $(2,-1,5)$, $(2,1,5)$ and $(3,3,4)$. The middle two represent inverse classes and are distinct, so the class group is cyclic of order four. Choose an order-four class character $\eta$ and take its odd weight-one theta series $g$. The square $\eta^2$ is the nontrivial genus character. By genus theory it is the pullback of either quadratic character of discriminant $-3$ or $13$, whose product cuts out $F$. Thus $g\otimes g^*$ decomposes as the sum of the four characters with discriminants $1,-3,13,-39$. The $L$-function with $E$ therefore factors as
\[
L(E\otimes g\otimes g^*,s)=L(E,s)L(E^{-3},s)L(E^{13},s)L(E^{-39},s).
\]
[Castella–Hsieh, §1.2](https://web.math.ucsb.edu/~castella/Kato.pdf#page=4)

Each auxiliary discriminant is coprime to the conductor and has character value $+1$ at $-234446$. The twists have positive sign and conductor $d^2\cdot234446$ for their discriminants $d$. For $M=|d|$, the folded Mellin integral yields the direct sum $2\sum_{j\ge1}a_j\chi_d(j)e^{-2\pi j/(M\sqrt{234446})}/j$. The replay uses the existing exact point-count implementation, outward-directed fixed-point powers, and the Hasse bound $|a_j|\le2j$. With $B=80M$ and cutoff $22B$, its omitted tail is bounded by $4(1+B)(3/8)^{22}$. The resulting certified intervals are

| $d$ | Lower bound | Upper bound |
| ---: | ---: | ---: |
| $-3$ | $7.39585$ | $7.39586$ |
| $13$ | $13.19153$ | $13.19154$ |
| $-39$ | $4.10247$ | $4.10249$ |

[Directed replay](../kato_companions_234446.py)

The prime $p=11$ is good ordinary because $a_{11}=-6$. It splits in $F$, and the two genus characters take value $-1$ at 11. Consequently the two eigenvalues of $g$ at 11 are $i,-i$ in either order, so the theta series is $p$-regular. The only inert bad prime is $117223$, where the minimal discriminant valuation is one and the residual representation is ramified by the Tate-curve description. At 3 the trace is $-3$, so the mod-11 characteristic polynomial has nonsquare discriminant $(-3)^2-12\equiv8$. This proves residual irreducibility. These facts verify the hypotheses of Castella–Hsieh Theorem A with $N^-=117223$. In particular the generalised Kato classes vanish, since their nonvanishing would force the rational $11$-adic Selmer dimension to be two, whereas the four rational points give dimension at least four. The auxiliary classes and signs here are exact. [Theorem A and its hypotheses](https://web.math.ucsb.edu/~castella/Kato.pdf#page=4) · [Mellin replay and exact local sign inputs](../mellin_signs_234446.py)

There is also an exact lower bound on the corresponding definite anticyclotomic theta series $\Theta_{f/F}$. Since the quadratic twist by $-39$ has analytic rank zero, its rational $11$-adic Selmer dimension is zero by the rank-zero theorem, so the $F$-Selmer group has only its positive conjugation eigenspace. In §5.5 of Castella–Hsieh the augmentation part of the Selmer characteristic series then has order $2\sum_i r_i d_i$ with $r_i\ge1$ and $\sum_i d_i=\dim\operatorname{Sel}(\mathbb Q,V_{11}E)$. The divisibility $(L_p)\supseteq(\Theta_{f/F}^2)$ used in that same section implies $\operatorname{ord}_T\Theta_{f/F}\ge\sum_i r_i d_i\ge4$. This deduction is independent of the unknown complex second derivative. [Castella–Hsieh, equations (5.9)–(5.11)](https://web.math.ucsb.edu/~castella/Kato.pdf#page=25)

## CM case at 13

Use $K=\mathbb Q(i)$ and split auxiliary primes $\ell_1=41$, $\ell_2=73$. At each $\ell$, choose $r_\ell^2=-1\bmod\ell$ and a quartic character $\nu_\ell$ of $\mathbb F_\ell^\times$. For a principal ideal $(a+bi)$ prime to $\ell$, put
\[
\lambda_\ell((a+bi))=\left(\frac{a+r_\ell b}{\ell}\right)\nu_\ell(a^2+b^2).
\]
Since $\ell\equiv1\pmod8$, the Legendre factor is one on the Gaussian units, and the norm of a unit is one. Thus this defines a ray class character, of conductor $\ell\mathcal O_K$. Its two residue-field exponents relative to $\nu_\ell$ are 3 and 1. Conjugation interchanges them, so $\phi_\ell=\lambda_\ell^{1-c}$ equals the pullback of the rational quadratic character of discriminant $\ell$. Both finite characters are $13$-regular, since each ratio $\phi_\ell(\mathfrak p)=(13/\ell)=-1$ at a prime above $13$. Also $13=3^2+2^2$ is good ordinary for this curve. The character $\lambda_0=\psi_E\lambda_{41}^{-c}\lambda_{73}^{-c}$ is ordinary and distinguished at 13 because the two split Frobenius values for the curve are respectively a unit and a nonunit, and multiplication by finite character values preserves these valuations.

Tensor induction over the same quadratic field splits the triple product with characters $\lambda_0,\lambda_{41},\lambda_{73}$ into the Hecke characters $\psi_E$, $\psi_E\phi_{41}$, $\psi_E\phi_{73}$ and $\psi_E\phi_{41}\phi_{73}$. These give the rational congruent-number curves with parameters $d$, $41d$, $73d$ and $41\cdot73d$. All four parameters are squarefree and $3\bmod8$, so all four signs are positive. At a rational finite prime where all quadratic twists are unramified, their local root-number product is one by the unramified twist formula. At 41 or 73, the two ramified twists have conductor exponent two and differ by an unramified quadratic twist, so their signs coincide. The other two are unramified. This verifies the finite sign condition on the triple as well.

For each parameter, let $A$ and $B$ count the signed ternary representations with $z^2$ coefficients 32 and 8. To compute them efficiently, for each $z$ count the representations of $d-8z^2$ as $y^2+2x^2$ in $\mathbb Z[\sqrt{-2}]$. This ring is norm Euclidean by rounding both coordinates, so the count is twice the product of the split-prime exponent-plus-one factors, and is zero if an inert exponent is odd. The split odd primes are exactly $1,3\bmod8$. This gives

| Parameter | $A$ | $B$ | $2A-B$ |
| ---: | ---: | ---: | ---: |
| $57715$ | $192$ | $384$ | $0$ |
| $2366315$ | $3392$ | $6720$ | $64$ |
| $4213195$ | $2176$ | $4416$ | $-64$ |
| $172740995$ | $19456$ | $39168$ | $-256$ |

Tunnell's formula verifies the three auxiliary nonvanishings required by Castella's Theorems A and B. The hypotheses use the twisted CM construction with all three theta series over $K$. An ordinary adjoint pair taken over $K$ for the original untwisted weight-two form would instead include the quadratic self-twist of $E$. With the explicit twisted triple the generalised Kato class $\kappa_{13}$ vanishes by Theorem B, as the rational $13$-adic Selmer dimension is at least four. [Exact count replay](../congruent_kato_companions.py) · [Tunnell's formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) · [Castella, Theorems A and B and §6.1](https://arxiv.org/html/2204.09608v3)

The CM anticyclotomic Katz series also has vanishing order at least four. Castella's Theorem 4.1.3 identifies its characteristic ideal with the torsion anticyclotomic Selmer dual whose strict and full local conditions agree at the base with the Bloch–Kato conditions for the conjugate character, as in Remark 4.1.2. Restriction injects this base Selmer group into the anticyclotomic invariants by inflation–restriction. The requisite global invariants of the discrete coefficient module over the anticyclotomic tower are zero: the ordinary ramified CM line has prime-to-$p$ inertia of order $p-1$ at one prime over $p$, which remains in the pro-$p$ extension. The local conditions are preserved under restriction, so the injection suffices for a specialization corank of at least four from the rational points, without requiring surjectivity of the control map. Localizing the dual module at the augmentation prime gives a torsion module over a discrete valuation ring, so its length is at least the dimension of its quotient by the uniformizer. Consequently the Katz series has order at least four. On the diagonal of Proposition 3.3.1, use the local parameter $W=\mathbf u^{-1}(1+S_1)-1$ at $(S_1,S_2)=(\mathbf u-1,\mathbf u-1)$, so $W_1=W$ and $W_2=0$. The other three Katz factors are nonzero at zero by their interpolation formula and the verified companion central values. Thus the squared $p$-adic triple product has order at least four, and its square root has order at least two in $W$. [Castella, Proposition 3.3.1, Theorem 4.1.3, and §6.2](https://arxiv.org/html/2204.09608v3)

## The precise complex comparison

In both constructions the complex product is $F(s)=L(E,s)\prod_{j=1}^3 L_j(s)$ with $\prod_jL_j(1)\ne0$. Therefore $F''(1)=L''(E,1)\prod_j L_j(1)$ and the fourth-order vanishing test is identical. An implication from $F''(1)\ne0$ to nonvanishing of an associated generalised Kato class for either explicit triple would settle that rank-four curve: the arithmetic dimension already forces the classes to vanish. The non-CM implication is the complex direction of Darmon–Rotger Conjecture 3.2 for these data. The corresponding CM implication would use Castella's twisted class. The theorems used here supply class criteria and vanishing in $p$-adic Taylor variables. The required implication concerns the second derivative in the complex spectral variable and remains unproved here. An ordinary Heegner first derivative of an Artin product containing $L(E,s)$ already vanishes because $L(E,1)=L'(E,1)=0$ and the companion factors are holomorphic. [Darmon–Rotger, Conjecture 3.2](https://web.mat.upc.edu/victor.rotger/docs/DR2b.pdf#page=12) · [Formal product coefficient](../KatoCompanions.lean)
