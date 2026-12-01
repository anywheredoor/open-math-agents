# Four third derivatives of one elliptic-unit system at 57715

For $E=E_{57715}$ over $K=\mathbb Q(i)$ and $p=13,29$, one genuine elliptic-unit Euler system generates the full two-variable relaxed Iwasawa cohomology in degree one. In every primitive one-variable direction its specialization has exact augmentation order three. The third derived classes for the cyclotomic, anticyclotomic and two CM directions form a basis of the projected $p$-adic Mordell–Weil lattice. [Integral Selmer setup](congruent-anticyclotomic-norm-57715.md#integral-selmer-presentations) · [Finite cofactor calculation in Lean](../CongruentHeights57715.lean)

## The four cubic cofactors

Write $\Lambda=\mathbb Z_p[[U,V]]$ with cyclotomic and anticyclotomic variables, and $I=(U,V)$. Work on one CM Tate line. The relaxed complex $C_{\rm rel}$ uses the full local conditions at both ordinary places. Its base $H^1$ is the ordinary Mordell–Weil lattice $L\cong\mathbb Z_p^4$, and its base $H^2$ is the dual of the strict lattice $W$ on the opposite line. Indeed, by the surjectivity of the formal-logarithm localization the ordinary and relaxed degree-one groups agree at the base, and the strict lattice is the kernel of that primitive localization. Duality gives $H^2$. The local cohomology checks in the integral setup give no other degrees. Therefore $C_{\rm rel}$ has a minimal representative $[\Lambda^4\xrightarrow{D_{\rm rel}}\Lambda^3]$ in degrees one and two, where all entries of the differential belong to $I$.

By naturality of the Bockstein for the map from ordinary to relaxed conditions, the linear part of $D_{\rm rel}$ is the ordinary height followed by the quotient $L^\vee\to W^\vee$. In the projected rational bases, let $R$ have as its columns $e_j-(\ell_j/\ell_1)e_1$ for $j=2,3,4$. The linear part is
\[
R^{\mathsf T}(UH+Vi_0^{-1}J),
\]
up to integral unit normalizations. For $(u,v)$ in the tangent space, write $k(u,v)$ for the column of signed maximal minors of this $3\times4$ matrix. Equivalently $k(u,v)=\operatorname{adj}(uH+vi_0^{-1}J)\ell/\ell_1$. Lean checks the following tables, with one row per direction.

| Direction | $k(u,v)^{\mathsf T}\bmod13$ | $k(u,v)^{\mathsf T}\bmod29$ |
|---|---|---|
| $(1,0)$ | $(2,12,11,3)$ | $(24,7,21,17)$ |
| $(0,1)$ | $(3,7,7,5)$ | $(6,0,22,13)$ |
| $(1,1)$ | $(4,0,3,7)$ | $(17,2,0,2)$ |
| $(1,-1)$ | $(8,9,0,7)$ | $(0,14,0,18)$ |

The determinant of each table is $5$ in its residue field. Hence the four cubic components form a basis of $I^3/I^4$ over $\mathbb Z_p$. Indeed evaluating the cubic monomials at these four directions has determinant a unit at both odd primes. The two-variable map sending each direction to its line of derived classes is therefore the degree-three Veronese map followed by an integral linear change of coordinates in the target. [Height normalization](congruent-height-pencil-57715.md#all-directions-of-the-katz-function-and-fixed-weight-twists)

## The entire relaxed complex

Let $m\in\Lambda^4$ be the vector of signed maximal minors of $D_{\rm rel}$. The entries generate $I^3$ by the cubic coefficient computation and Nakayama's lemma, and have no common height-one divisor. Since $\Lambda$ is a UFD, $m$ generates the kernel: over the fraction field the kernel is spanned by $m$, and an integral column proportional to $m$ has scalar in $\Lambda$ because its denominator must divide every entry. Thus $H^1(C_{\rm rel})=\Lambda m$.

In fact the whole differential has a simple integral normal form. Set $q=(U^3,U^2V,UV^2,V^3)^{\mathsf T}$. Write $m=Bq$, where the cubic coefficient matrix $B(0,0)$ is invertible over $\mathbb Z_p$ by the calculation above. Hence $B\in\operatorname{GL}_4(\Lambda)$. Every row of $D_{\rm rel}B$ is a syzygy of $q$. The three rows of
\[
S=\begin{pmatrix}-V&U&0&0\\0&-V&U&0\\0&0&-V&U\end{pmatrix}
\]
generate these syzygies. To see this, reduce a relation modulo $U$, divide its last coefficient by $U$, and subtract a multiple of the last row. Divide the remaining relation by $U$ and repeat. Thus $D_{\rm rel}B=CS$ for a square matrix $C$. Comparing the maximal-minor ideals gives $I^3=(\det C)I^3$, so $C$ is invertible by Nakayama's lemma. In particular, $D_{\rm rel}$ is integrally equivalent to $S$ and
\[
H^2(C_{\rm rel})\cong
\operatorname{Hom}_{\mathbb Z_p}(\Lambda/I^3,\mathbb Z_p)
\]
with the action dual to multiplication. The identification sends the three target generators to the duals of $U^2,UV,V^2$. The column relations leave at most three quadratic dual generators, two linear ones and one constant one, and the six displayed duals are independent over $\mathbb Z_p$. This accounts for the codimension-two module that is invisible to its characteristic divisor.

For example, in the layer with cyclotomic degree $p^n$ and anticyclotomic degree $p^j$, the relaxed $H^2$ is $\mathbb Z_p^3\oplus(\mathbb Z/p^{\min(n,j)}\mathbb Z)^3$ as a $\mathbb Z_p$-module. Derived specialization computes it by quotienting the preceding $H^2$ since the complex ends in degree two. On this module $((1+U)^{p^n}-1)$ acts by $p^nU$ times a unit, and similarly for $V$. Both $UM$ and $VM$ equal the span of the three duals of degree at most one, where $M=H^2(C_{\rm rel})$.

## Identifying the generator by elliptic-unit reciprocity

Let $\mathfrak a=(11)$ and use Agboola–Howard's twisted elliptic-unit system $c_{\mathfrak a}$. Its smoothing factor has augmentation $\psi_{\mathfrak p^*}(\operatorname{Fr}_{\mathfrak a})-N\mathfrak a=-132$. Indeed $11$ is inert and of good reduction, so the Frobenius over $\mathbb F_{11}$ has characteristic polynomial $X^2+11$ and its square acts as $-11$ over $\mathbb F_{121}$. Thus the smoothing factor is a unit at both primes. The prime-to-$p$ Hecke conductor is $\mathfrak f=(1+i)^3(57715)$. Its ray class degree is $2^{26}\cdot27$: the contributions to the unit group modulo $\mathfrak f$ are $4$, $4^2$, $48$, $16^2$ and $96^2$, with a quotient by the four Gaussian units. Neither $13$ nor $29$ divides this degree. Hence the ordinary local Coleman map in Proposition 2.3.4 is an integral isomorphism after extending to the completed unramified coefficient ring, with no denominator from the tame descent. It sends the localization of $c_{\mathfrak a}$ to the ordinary Katz generator times the unit smoothing factor. [Agboola–Howard, §2.1 and Proposition 2.3.4](https://web.math.ucsb.edu/~agboola/papers/bisi_aif_2006.pdf#page=26)

The triangle from ordinary to relaxed conditions yields
\[
0\longrightarrow \Lambda m\xrightarrow{\operatorname{loc}}\Lambda
\longrightarrow H^2(C_+)\longrightarrow H^2(C_{\rm rel})\longrightarrow0 .
\]
The ordinary degree-one group vanishes since its square presentation has nonzero determinant. The last module has trivial characteristic ideal because $I^3$ kills it. Thus the image of $m$ generates the ordinary characteristic ideal, which by Rubin's main conjecture is the ordinary Katz ideal. Comparing under the integral Coleman map shows that $c_{\mathfrak a}$ is a unit multiple of $m$ after extending coefficients. Unitness descends since the class and $m$ are both integral over $\Lambda$ and the residue-field map is injective. The same conclusion could be obtained by combining Rubin's characteristic-ideal formula for the elliptic-unit quotient with the unit smoothing factor. [Rubin's theorem in Agboola–Howard, Theorem 2.4.7](https://web.math.ucsb.edu/~agboola/papers/bisi_aif_2006.pdf#page=30)

## Derivatives in every primitive direction

For $(a,b)\in\mathbb Z_p^2$ primitive, put $U=(1+t)^a-1$ and $V=(1+t)^b-1$. On this line $D_{\rm rel}$ is $t$ times a matrix with a unit maximal minor, since $k(a,b)\bmod p$ does not vanish. The specialized complex in degrees one and two has free rank-one $H^1$ and $H^2=(\mathbb Z_p[[t]]/(t))^3$. The specialization of $c_{\mathfrak a}$ is $t^3$ times a generator of that $H^1$ because the signed cofactors specialize to $t^3$ times a primitive column in the kernel. The divided class projects to a unit multiple of $k(a,b)$ at the base. In the anticyclotomic direction this is the primitive line already computed from the reflected Selmer complex. In the cyclotomic direction it is the height-dual line computed independently from the Kato derivative. The two one-place directions complete these to a basis at each prime. [Anticyclotomic norm line](congruent-anticyclotomic-norm-57715.md#the-integral-anticyclotomic-complex-and-its-norm-direction) · [Cyclotomic Kato derivative](congruent-third-kato-derivative-57715.md#the-exact-first-nonzero-cyclotomic-derivative)

In the layer of degree $p^n$ along any of these directions, and more generally along any primitive direction, the degree-one complex gives $H^1\cong\mathbb Z_p[\Gamma_n]\oplus\mathbb Z_p^3$, by the form $[tI_3\  0]$. The three extra summands are generated by group norms and the compatible Euler system lies in the group-ring summand in these bases. For $n\geq1$, its class in $t^3H^1/t^4H^1$ has exact additive order $p^n$. Indeed $t^3/t^4$ in the ordinary group ring is cyclic of order $p^n$ for $p>3$, by reducing the relation $(1+t)^{p^n}-1$ modulo $t^4$. The primitive scalar multiplying $t^3$ preserves its order.

This produces a nonzero exterior product of four arithmetic specializations of one elliptic-unit system. A comparison of that exterior product with the complex leading term would require an archimedean regulator formula. The calculation here supplies the $p$-adic lattice and leaves the exact complex equality $L''(E_{57715},1)=0$ open.
