# Exact cyclotomic norm laws for a rank-two control

The $E_{41}$ reweighting can be made strictly integral and can match the quartic ordinary residues of $E_{57715}$ at both $13$ and $29$. Its primitive multiplier has norm exactly $p^2$ in every layer and satisfies the exact norm identity between consecutive layers. It preserves every valuation outside $p$ of each primitive symbol coefficient. The complex reconstruction is twice the completed $L$-function of $E_{41}$, so its order is still two. [Shift estimates and the analytic-order-two control](congruent-invisible-ideal-shifts-57715.md#exact-order-four-on-the-existing-analytic-order-two-control)

## The integer multiplier

Take $h=2/41$ and use
\[
B(x)=(2-x^{109}-x^{-109})\sum_{j=-5}^5x^j
\in\mathbb Z[x,x^{-1}].
\]
It is symmetric and has constant Laurent coefficient $2$. For $p=13,29$ the principal part of $h$ generates the wild units and its exponent in the generator $1+p$ reduces to $\rho_p=5,28$, respectively. At $x=\eta(h)$ its first nonzero ordinary coefficient has degree two and is $-11(109\rho_p)^2\pmod p$. Multiplication by the original quadratic residues $4,26$ of $E_{41}$ gives the quartic residues $8,22$ of $E_{57715}$ in the common raw cusp-symbol normalization. The squared ordinary roots of both curves agree modulo each of these primes. The symmetry of $B$ preserves the finite-twist functional equation. [Lean residue arithmetic](../CongruentLogPeriods.lean) · [Target cusp-symbol normalization](congruent-cyclotomic-jet-57715.md#the-finite-augmentation-calculation)

Every nonconstant term of $B$ gives a fixed shift by a nonzero power of $2/41$. Both $2$ and $41$ have trivial local Euler polynomial for $E_{41}$, and the shifted direct diagonal coefficients vanish. The off-diagonal and reflected contributions tend to zero as in the preceding shift estimates. Consequently the reconstructed completed function is $2\Lambda(E_{41},s)$, locally uniformly for complex $s$. In particular the second derivative is nonzero. This scale factor is the constant Laurent coefficient of the chosen integer multiplier.

## Exact norm down the tower

Let $Q_m=\mathbb Q(\zeta_{p^m})$ with $p=13$ or $29$ and $m\ge1$. For a primitive wild character $\eta$ of order $p^m$, the number $x=\eta(h)$ is a primitive $p^m$-th root. The factorizations
\[
2-x^{109}-x^{-109}=(1-x^{109})(1-x^{-109}),\qquad
\sum_{j=-5}^5x^j=x^{-5}\frac{1-x^{11}}{1-x}
\]
show that the first factor has absolute field norm $p^2$ and that the second is a cyclotomic unit of norm $1$. Indeed each $1-x^a$ in these expressions has norm $\Phi_{p^m}(1)=p$ because its exponent $a$ is prime to $p$. The quotient $(1-x^{11})/(1-x)$ is an algebraic integer and has norm one. Therefore
\[
\operatorname{Nm}_{Q_m/\mathbb Q}B(x)=p^2,\qquad
v_{\mathfrak l}(B(x))=0\quad (\mathfrak l\nmid p),\qquad
v_p(B(x))=\frac{2}{\varphi(p^m)}.
\]
For $m\ge2$, the conjugates over $Q_{m-1}$ are obtained by $x\mapsto\omega x$ for $\omega^p=1$. Multiplying the two factorizations over $\omega$ gives the exact identity
\[
\operatorname{Nm}_{Q_m/Q_{m-1}} B(x)=B(x^p).
\]
Here raising the $p$th roots to $109$, $-109$, or $11$ permutes them and their product is one. The multiplier comes from a single integer Laurent polynomial on the compatible wild labels, so its ordinary finite packets also project compatibly.

In the Gauss-normalized raw symbol convention, let $Z_m$ be the primitive $E_{41}$ sample at a fixed primitive character of order $p^m$, with the level-dependent ordinary unit removed. The cusp-symbol formula puts it in $Q_m$, and the ordinary order two gives $v_p(Z_m)=2/\varphi(p^m)$. Write $I_m=\operatorname{Nm}_{Q_m/\mathbb Q}Z_m$. The finite complex functional equation gives the square constraint on $I_m$: after multiplication of $Z_m$ by a $p$-power root of unity, it lies in the real subfield, and that root of unity has norm one. Locally the norm of a unit in $\mathbb Q_p(\zeta_{p^m})$ is congruent to one mod $p^m$, so $I_m/p^2\in(\mathbb Q^\times)^2\cap(1+p^m\mathbb Z_p)$. For the reweighted family,
\[
\frac{\operatorname{Nm}_{Q_m/\mathbb Q}(B(x)Z_m)}{p^4}=\frac{I_m}{p^2}
\in(\mathbb Q^\times)^2\cap(1+p^m\mathbb Z_p).
\]
Thus the quartic valuation, the square condition, the principal unit congruence at every primitive level, and the resulting cumulative $p^{4m}$ law all occur here with analytic order two. The integer multiplier introduces no auxiliary prime into the field norm. [Norm conditions in the rank-four calculation](congruent-principal-twist-reconstruction.md#relative-complex-leading-term-quotient-in-the-tower)

## The genuine first-layer norms

The actual normalized norm units can be distinguished already at the first layer. If $b_0,\ldots,b_{p-1}$ are the raw cusp buckets at modulus $p^2$, the primitive sample in this convention is $\sum_j b_j\zeta_p^j$. Its norm is the determinant of multiplication on the basis $1,\zeta_p,\ldots,\zeta_p^{p-2}$. In this basis the entry in row $i$, column $j$ is $b_{i-j\bmod p}-b_{p-1-j\bmod p}$, using $\zeta_p^{p-1}=-\sum_{i=0}^{p-2}\zeta_p^i$. The exact cusp recurrence and fraction-free determinant elimination give the following values for the norm unit $I_1/p^r$, where $r$ is the ordinary order of the genuine packet.

| Curve parameter | $p$ | $r$ | $I_1/p^r\bmod p^2$ | $v_2(I_1/p^r)$ |
|---:|---:|---:|---:|---:|
| $41$ | $13$ | $2$ | $131$ | $36$ |
| $57715$ | $13$ | $4$ | $118$ | $36$ |
| $41$ | $29$ | $2$ | $88$ | $140$ |
| $57715$ | $29$ | $4$ | $581$ | $84$ |

The reweighting by $B$ preserves the $E_{41}$ normalized unit exactly. The two genuine normalized units at each prime satisfy the same necessary congruence $1\pmod p$ and give different residues at the next depth. These are distinctions between the full arithmetic samples, beyond the shared tower laws. [Cusp recurrence and raw buckets](../congruent_cyclotomic_jet.c)

## Keeping the complex normalization fixed

The simpler multiplier $D(x^{11})=1-(x^{11}+x^{-11})/2$ also matches the two leading residues: relative to $D(x)$ its leading coefficient is multiplied by $11^2\equiv4\pmod{13}$ and $11^2\equiv5\pmod{29}$. It has constant Laurent coefficient one and leaves the reconstructed completed function itself unchanged. In this version every reweighted raw primitive coefficient is still a global algebraic integer. In the modular-symbol Fourier sum the even character pairs $a$ with $-a$ without fixed points, and the two integral plus symbols agree, so $Z_m\in2\mathbb Z[\zeta_{p^m}]$ in the raw cusp normalization. This absorbs the only denominator of $D$. Its field norm is $p^2\,2^{-\varphi(p^m)}$, so after dividing by $p^2$ the extra factor is a rational square and is $1$ modulo $p^m$ by Euler's theorem. Its valuations at odd primes other than $p$ are zero. [Integral cusp symbols](congruent-cyclotomic-jet-57715.md#modular-symbols-and-their-normalization)

## Arbitrarily deep agreement of centered finite ordinary data

There is a separate approximation construction for finite lists of ordinary coefficients and character values. It uses the same bad ratio $h$. For either curve and either prime, write $x$ for the ordinary group variable given by the principal class of $h$. Center its ordinary series by the square root of the conductor-label factor in the finite character functional equation. In the convention $Z_\eta=\bar\eta(N)\overline{Z_\eta}$ this means multiplying by $[N]^{1/2}$. The stabilized ordinary root belongs to $\mathbb Q_p$, so the reflection relation holds on the stabilized values as well. The centered series is invariant under $x\mapsto x^{-1}$. This follows on all finite-order characters from the functional equation and then in the Iwasawa algebra by finite group-ring inversion. [Finite-character phase convention](congruent-principal-twist-reconstruction.md#relative-complex-leading-term-quotient-in-the-tower)

Put $u=x+x^{-1}-2$. The invariant ring is exactly $\mathbb Z_p[[u]]$. Indeed $w=x^{1/2}-x^{-1/2}$ is an integral local coordinate with linear coefficient one, reflection changes $w$ to $-w$, and $w^2=u$. Write the two centered series as $uU_{41,p}(u)$ and $u^2U_{57715,p}(u)$ with the indicated $U$ units. Their formal quotient $R_p(u)=uU_{57715,p}(u)/U_{41,p}(u)$ has exact $u$-order one.

Fix precision $p^A$ and a cutoff degree $L$ with $A,L\ge1$. Choose integers $a_j$ for $1\le j\le L$ by the Chinese remainder theorem so that $P(x)=\sum_{j=1}^L a_j u^j$ matches $R_p(u)$ modulo $(p^A,u^{L+1})$ at both primes. Let $c_0$ be the constant Laurent coefficient of $P$. The balanced powers-of-three product $B_{L+1}(x)$ from the fractional ideal calculation has constant Laurent coefficient one and ordinary $u$-order $L+1$ at both primes. Hence the Laurent polynomial
\[
M(x)=P(x)+(1-c_0)B_{L+1}(x)
\]
is symmetric, belongs to $\mathbb Z[1/2][x,x^{-1}]$, has constant Laurent coefficient one, and gives the prescribed agreement at both primes. Because the first $u$-coefficient is already a unit, the reweighted $E_{41}$ ordinary series has exact order four. Every nonconstant term again contributes zero to the complex reconstruction. The reconstructed entire completed function of the control is unchanged.

In particular, a finite set of ordinary primitive-character evaluations can be matched to any prescribed $p$-adic accuracy after stabilization and phase centering: at a primitive character of order $p^j$ the value of $u=(x-1)^2/x$ has valuation $2/\varphi(p^j)$, so a sufficiently large $L$ makes the omitted terms arbitrarily small at those levels. This approximation uses a separate multiplier for each finite precision and set of levels. The exact norm law for the integer multiplier $B$ and the arbitrary finite approximation for $M$ give distinct comparisons. [Laurent polynomial with unit constant coefficient and high ordinary order](congruent-invisible-ideal-shifts-57715.md#symmetric-multipliers-of-arbitrary-ordinary-order)

The exact genuine primitive samples contain information beyond these tower laws. The norm relations do not compare the absolute leading coefficient at the trivial character with its counterpart in a different realization.
