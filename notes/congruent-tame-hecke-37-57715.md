# Recovering a genuine Hecke trace from the mixed central values at 37

For $E=E_{57715}:y^2=x^3-57715^2x$, the integral Mazur–Tate element with conductors 81 and 37 detects $a_{37}(E)$ modulo 9 from the twists that are nontrivial at 37. It distinguishes the order-two packet from $E_{145}$ that passed the purely cyclotomic phase, valuation, and leading-coefficient tests. The argument uses a tame quotient where augmentation of an invariant element has a factor of 9. [The order-two control](congruent-supersingular-phase-control-57715.md)

## What the nontrivial tame evaluations determine

For a wild character of exact order $3^n$ at conductor $q=3^{n+1}$, write $X=\chi(4)$ and $\mathcal O_n=\mathbf Z_3[X]$. Take a good prime $\ell\ne3$ and the cyclic quotient $H$ of $(\mathbf Z/\ell)^\times$ of order $h=3^k$ with $k=v_3(\ell-1)$. Its generator will be $Y$. Project the Mazur–Tate element of conductor $q\ell$ to $\mathcal O_n[H]$ and call it $A(X,Y)$. Write $B(X)$ for the primitive wild value of conductor $q$. In this normalization, modular symbols are integral at 3 and their common scalar is the same at both conductors. The exact Hecke distribution relation is
\[
 A(X,1)=(a_\ell-X^j-X^{-j})B(X),\qquad X^j=\chi(\ell).
\]
For the vertical primitive $\lambda(a/q)$, $T_\ell$ sums $\lambda((a+tq)/(q\ell))$ over $t\bmod\ell$ and includes $\lambda(\ell a/q)$. Of the first terms exactly one has numerator divisible by $\ell$ and reduces to $\lambda(a\ell^{-1}/q)$. Removing that term and the separate $\ell a/q$ term gives the two group elements in the formula. Summation over the wild group proves the stated equality. [Norm relations, Bullach–Honnor Proposition 2.4](https://dominikbullach.github.io/MazurTate.pdf#page=9)

All the values $A(X,\psi(Y))$ for nontrivial $\psi$ determine $A(X,Y)$ modulo $\mathcal O_n(1+Y+\cdots+Y^{h-1})$. Indeed the coefficient polynomial of any difference has degree at most $h-1$ and vanishes on all nontrivial $h$th roots of unity. Over the fraction field it is a multiple of their monic product, and its leading coefficient makes that multiple integral. Thus the nontrivial values determine $A(X,1)$ modulo $h\mathcal O_n$. A representative is obtained by subtracting the coefficient at $Y^0$ from every coefficient. The evaluations here are genuine Gauss-normalized complex central values, interpreted at 3 by Birch–Stevens. For fixed primitive $\chi$ all nontrivial tame characters have conductor $\ell$, so their products have conductor $q\ell$.

If $0\le v_3(B(X))<1$, two possible integer Hecke traces satisfying the same relation differ by a multiple of $h$. In fact the difference times $B(X)$ lies in $h\mathcal O_n$, and the trace difference has integer valuation. In the cyclotomic power basis this also follows from at least one coefficient of $B(X)$ being a 3-adic unit. Thus the Hecke trace modulo $h$ is a recoverable invariant of the nontrivial tame components and the lower-conductor packet together.

More precisely, keeping all those nontrivial evaluations fixed permits a change $\Delta a$ in the trace exactly when $\Delta a\, B/h$ is integral. Sufficiency comes from adding $(\Delta a\,B/h)(1+Y+\cdots+Y^{h-1})$ to $A$. This identifies precisely which trace changes the test measures.

## Exact computation for the rank-four curve and the control

At $q=81$ we use $\mathcal O_3=\mathbf Z_3[X]/(1+X^9+X^{18})$ and $37\equiv4^{21}\pmod {81}$. The single coefficient of $X^1$ in $A(X,Y)$ for $E_{57715}$, written as a row in tame degree $0$ through 8, is
\[
(12024,-3152,1200,7376,-9040,5640,512,-6208,1600).
\]
The coefficient of $X^1$ in $B$ is 5896 and that in $(X^{21}+X^{-21})B$ is 1840. The row sum 9952 gives $9952+1840=2\cdot5896$. The same calculation modulo 9 works using just the row after subtracting its first entry from every entry. Since $5896\equiv1\pmod9$, the recovered trace is 2 modulo 9, and the exact sum gives 2. The code computes only the two needed wild rows, using $X^{19}=-X-X^{10}$, to limit the local workload. [Exact row](congruent-tame-37-57715-row.log) · [Modular-symbol enumerator](../congruent_cyclotomic_jet.c)

For the reweighted order-two control use $Q=(1-X^{19})^2$ at this conductor. In the coefficient of $X^2$ the mixed row is
\[
(32,-232,-232,-304,1128,-424,-176,-384,80),
\]
the corresponding coefficient in $B$ is 200, and that in $(X^{21}+X^{-21})B$ is 112. Thus $-512+112=-2\cdot200$. Requiring the target trace 2 would change this augmentation by $4\cdot200$, which is nonzero modulo 9. The control therefore cannot preserve its nontrivial tame central values and satisfy this Hecke distribution relation for $E_{57715}$. Lean checks both normalized-row congruences, the coefficients of the two wild packets, and the invariance under adding a constant to the tame row. [Control replay](congruent-tame-37-control-row.log) · [Lean arithmetic](../CongruentSupersingular57715.lean)

## Separation of different quadratic twists in the family

This test applies to any substitution of genuinely different odd squarefree twists of $E_1$, both prime to 3, if the proposed substitute keeps the full nontrivial tame data of the other twist and has a primitive wild value of valuation less than one. The quadratic field of the quotient twist is ramified at some prime outside $\{2,3\}$, while the field of $E_1[3]$ is unramified there. The two fields are therefore disjoint. By Chebotarev there are good primes that split completely in the torsion field and are inert in the quotient field, with any fixed finite set of primes excluded. At each such prime $\ell$, the residual determinant gives $\ell\equiv1\pmod3$, and the residual trace gives $a_\ell(E_1)\equiv2\pmod3$. The two twist traces have opposite signs and differ modulo 3. The integral tame relation already detects this discrepancy with the quotient of order three.

## The real effect of the same genuine norm relation

Apply the complex damped reconstruction to the projection $A(X,1)$, interpreting the Gauss denominator as the one at wild conductor $q$. For any fixed good $\ell\nmid6$, the norm factor $a_\ell-[\ell]-[\ell]^{-1}$ has the following effect in that reconstruction:
\[
 A_q^{\rm norm}(1+\delta z)=
 (1-\ell^{-1})(a_\ell-\ell^{-\delta z})\,
 \frac{G(1+\delta z)}{\Omega_E(1-\rho4^{-\delta z})^4}
 +O_{E,\ell}(e^{-c_\ell h_q^{1/4}}),\qquad h_q=\log_3 q .
\]
Here $A_q^{\rm norm}$ is the same finite triangular test with the genuine wild projection as input, $G(s)=(1+3^{1-2s})L(E,s)$, and the other parameters and the fixed disk of $z$ are those of the Abel calculation. To derive the multiplier, fix a term $4^{-j}$ in the damping expansion. With $M=R/4^j$ let $S(M,s)$ be the earlier triangular sum. The original testing label gives $4^{j(1-s)}S(M,s)$. The label multiplied by $\ell$ gives, after the index substitution $m=4^j r$, the diagonal weight
\[
 4^{j(1-s)}\ell^{-1}\{a_\ell S(M,s)-\ell^{1-s} S(M/\ell,s)\}.
\]
This uses the actual Hecke recurrence $a_{\ell r}=a_\ell a_r-\ell a_{r/\ell}$ with absent terms taken as zero. The label divided by $\ell$ gives $4^{j(1-s)}\ell^{1-s} S(M/\ell,s)$. Replacing both triangular sums by $G(s)/\Omega_E$ and using the norm combination gives $(1-\ell^{-1})(a_\ell-\ell^{1-s})$. The same direct and dual estimates apply with the two fixed rational shifts. On $j\le\frac12\log_4 R$, both cutoffs are at least $\sqrt R/\ell$; the remaining damping tail and smoothing errors have the stated bound. [Abel estimate and its error terms](congruent-supersingular-abel-57715.md#uniform-complex-estimate-near-the-center)

With $\ell=37$ the real multiplier at the center is $36/37$, a nonzero number. In the 3-adic group ring the same norm factor is $2-X^j-X^{-j}=-(X^j-1)^2/X^j$ with $j=\log_3(37)/\log_3(4)$ in the generator convention and $v_3(j)=1$. It has exact $T$-order two over $\mathbf Q_3$ and reduced $T$-order six modulo 3. Thus the genuine norm factor adds two to each signed 3-adic order with no increase of complex order in the reconstructed germ. At wild depth three the reduced norm of the raw packet starts at $2T^{16}$, with the exponent decomposing into six for the parity factor, four for the target signed series, and six for the new norm factor. Lean verifies this coefficient. This isolates which extra order comes from the tame Hecke factor in the genuine data. The remaining complex bound still concerns the packet after accounting for that factor. [Lean norm computation](../CongruentSupersingular57715.lean)
