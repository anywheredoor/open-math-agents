# The same critical-value sum in the two absolute values

Consider the rank-four curve $E_d:y^2=x^3-d^2x$ with $d=57715$. Its Hecke character $\psi$ is over $K=\mathbb Q(i)$ and has conductor $\mathfrak f=(f_0)$. Fix a good split prime $p\geq5$, for example $p=13$, where direct point counting gives $\#E_d(\mathbb F_{13})=20$ and $a_{13}=-6$. Write $W$ for the valuation ring of the completed maximal unramified extension of $\mathbb Q_p$, and $\mu_\psi$ for the central twist of Katz's measure. The coordinates $x,y$ are Banwait's local units, with $\ell=\log_p x+\log_p y$ the cyclotomic logarithm. Use the moments
\[
N(a,b)=\int x^a y^{-b}\,d\mu_\psi\qquad(a,b\geq0).
\]
[Banwait, §§6.1 and 6.3](https://arxiv.org/html/2609.08431v1#S6.SS3) · [Rank and analytic certificates](congruent-rank-four-57715.md)

## Arbitrary precision in a fixed derivative order

For $r\geq1$, $m\geq0$, set $k=(p-1)p^m$ and form
\[
D_{r,k}=\sum_{j=0}^{r}(-1)^j\binom rj N(jk,(r-j)k)=\int(y^{-k}-x^k)^r\,d\mu_\psi.
\]
The Teichmüller components disappear after taking the $k$-th powers. Writing $h=m+1$, the exponential series at arguments in $p^h\mathbb Z_p$ is equal to $1+z$ modulo $p^{2h}$. For $n\geq2$, this follows from $nh-v_p(n!)\geq 2h$, since $v_p(n!)\leq(n-1)/(p-1)$ and $v_p(2!)=0$. In particular $y^{-k}-x^k=-k\ell\pmod{p^{2h}}$, and both quantities are in $p^h\mathbb Z_p$. Factoring the difference of their $r$-th powers and integrating gives
\[
D_{r,k}=(-k)^r\int\ell^r\,d\mu_\psi\pmod{p^{(r+1)h}W},\qquad
(-k)^{-r}D_{r,k}=\int\ell^r\,d\mu_\psi\pmod{p^hW}.
\]
The binomial identity and divisibility step are checked in Lean. The anticyclotomic analogue uses the critical samples $N(jk,jk)$, the integrand $(x^ky^{-k}-1)^r$, and the logarithm $\log_p x-\log_p y$. [Lean checks](../KatzCriticalMoments.lean)

For the cyclotomic coordinate $T$ determined by $1+p$, the moment is the $r$-th derivative at $t=0$ of the Katz series at $T=\exp(t\log_p(1+p))-1$. If its first $r$ coefficients vanish, it is $r!\log_p(1+p)^r$ times the coefficient of $T^r$. On $E_d$ the cyclotomic series has order at least four. Indeed, Rubin identifies the characteristic ideal with the ordinary cyclotomic $p$-adic $L$-function up to units, and Mazur control identifies the specialization corank with the base Selmer corank, which is at least four by the independent rational points. Localization at $(T)$ bounds the specialization dimension by the characteristic order. The Katz comparison preserves order since its scalar is nonzero and its series factor is a unit. In particular at $p=13$ the exact finite sums $D_{2,k}$ lie in $13^{3(m+1)}W$ for every $m$. [Banwait, Lemma 3.5 and the Rubin and Schneider inputs in §§3.4–4.1](https://arxiv.org/html/2609.08431v1#S3.SS2)

## Complex asymptotic of the actual interpolation sum

Set $q=\mathrm N\mathfrak f$, $w=1+rk$, $s_j=1+jk$ and $Q=2\pi/\sqrt{|d_K|}$. Banwait's Lemma 6.5 and Proposition 5.2 give $D_{r,k}=\iota_p(B_{r,k})\Omega_p^w$ for the algebraic number with complex expression
\[
B_{r,k}=\left(\frac{f_0}{\Omega_\infty}\right)^w
\sum_{j=0}^r(-1)^j\binom rj\,\mathcal E_j\,\Gamma(s_j)\,Q^{w-s_j}\,L(\bar\psi^w,s_j),
\qquad
\mathcal E_j=\left(1-\frac{\pi_p^w}{p^{s_j}}\right)\left(1-\frac{\pi_p^w}{p^{w+1-s_j}}\right),
\]
where $\pi_p=\psi(\mathfrak p)$. Here $p\equiv1\pmod4$, so $w\equiv1\pmod4$ and the finite character of $\bar\psi^w$ has the same conductor $\mathfrak f$ as $\bar\psi$, since it has values in $\mu_4$. Thus the primitive series in the display equals the series with the Euler factors at $\mathfrak f$ omitted in Banwait's formula. [Banwait, Proposition 5.2 and Lemma 6.5](https://arxiv.org/html/2609.08431v1#S5.SS1)

Write $C_w(s)=(\sqrt q/Q)^s\Gamma(s)L(\bar\psi^w,s)$. Its functional equation reflects $s$ in $(w+1)/2$ with a sign $\varepsilon_w\in\{1,-1\}$. Indeed conjugating ideals interchanges $\psi^w$ and $\bar\psi^w$, so the two series agree. The identity $s_{r-j}=w+1-s_j$ gives the same absolute value for both completed terms. After dividing by $C_w(w)$, each interior $C_w(s_j)$ tends to zero. On the right half of the samples the gamma ratio is at most $(1+jk)^{-(r-j)k}$ for $0<j<r$. The unitary series $L(\bar\psi^w,w/2+u)$ tends to 1 uniformly in $w$ as the real variable $u$ tends to $+\infty$, by comparison of the absolute tail with $\zeta_K(u)-1$. At $u=1/2$ a polynomial bound suffices. On $\Re u=3/2$ the same Dirichlet-series bound holds, and on $\Re u=-1/2$ the functional equation gives $O((1+w+|\Im u|)^2)$, since the gamma arguments differ by two after taking absolute values. Apply Phragmén–Lindelöf to the unitary series divided by $(w+2+u)^2$ in this strip to obtain $O(w^2)$ at the center. Reflection gives the estimates on the left half. In particular $C_w(1)=\varepsilon_w C_w(w)\ne0$ for large $k$.

The factor $\Gamma(s_j)Q^{w-s_j}L(\bar\psi^w,s_j)$ equals $Q^w q^{-s_j/2}C_w(s_j)$. The Euler factors satisfy $\mathcal E_0=\mathcal E_r\ne0$, and $|\mathcal E_j/\mathcal E_0|$ is uniformly bounded. In fact, if $v_j=|s_j-(w+1)/2|$, the two subtracted terms in $\mathcal E_j$ have moduli $p^{-1/2-v_j}$ and $p^{-1/2+v_j}$. The upper bound is $4p^{v_j}$, whereas the reverse triangle inequality at $j=0$ gives a lower bound $\gg_p p^{v_0}$ as $k$ grows. Since $v_j\leq v_0$, the claim follows. Consequently the entire complex sum is asymptotic to the interpolation term at $s=1$:
\[
\boxed{B_{r,k}=\left(\frac{f_0}{\Omega_\infty}\right)^w
\mathcal E_0\,Q^{w-1}\,L(\bar\psi^w,1)\bigl(1+O_{E,p,r}(q^{-k/2})\bigr).}
\]
To see the error, divide by the displayed leading term. Every $j\geq1$ contributes the factor $q^{-jk/2}$, while $C_w(s_j)/C_w(1)$ and $\mathcal E_j/\mathcal E_0$ are bounded. This uses $q>1$, which holds here. It also proves $B_{r,k}\ne0$ for all sufficiently large $m$, regardless of the higher-weight root numbers.

For $r=2$ the same algebraic sequence thus consists of nonzero values of increasing $13$-adic valuation whose complex interpolation expression is controlled by a moving-weight endpoint. The known cyclotomic vanishing supplies the former, and the functional equation plus the archimedean gamma factor supply the latter. The calculation gives no implication for $L''(E_d,1)$. A proof by comparison would need an additional identity relating fixed-weight derivatives to critical values after canceling the endpoint term, together with a reason those modified sums retain the required $p$-adic moment.

## A mixed cubic coefficient isolated by two critical values

Use $p=13$ and extend the moments to the tame-trivial branch by
\[
F(a,b)=\int\langle x\rangle^a\langle y\rangle^{-b}\,d\mu_\psi,\qquad
G(a,b)=\langle q\rangle^{(a-b)/4}F(a,b),\qquad a,b\in\mathbb Z_{13}.
\]
For nonnegative multiples $a,b$ of $2(p-1)$, the functional equation in weight $w=1+a+b$ gives
\[
F(a,b)=\varepsilon_w q^{(b-a)/2} F(b,a),\qquad G(a,b)^2=G(b,a)^2.
\]
The first equality holds because the two Euler factors only exchange order under swapping, the gamma-completed values differ by $\varepsilon_w$, and the two powers of $q$ are $q^{-(a+1)/2}$ and $q^{-(b+1)/2}$. The Teichmüller part of $q^{(b-a)/2}$ is trivial for these exponents. Squaring removes the moving-weight sign. These pairs are dense in $\mathbb Z_{13}^2$, so the squared identity holds everywhere. Each side admits a convergent power series in $a,b$ on the closed unit bidisc, by the exponential series and the integrality of the measure. The identity is therefore also a power-series identity, by applying one-variable uniqueness in each variable. The power-series ring is an integral domain, so the whole branch has one sign, $G(a,b)=\pm G(b,a)$. The cyclotomic restriction $a=-b$ is nonzero and has even leading order by the sign $+1$ of $E_d$, the cyclotomic $p$-adic functional equation and the unit comparison. This forces the plus sign.

Put $u=(a-b)/2$, $v=(a+b)/2$, so that the normalized series $H(u,v)=G(v+u,v-u)$ is even in $u$. Its two axial restrictions have order at least four, using the cyclotomic result above and the [anticyclotomic Selmer calculation](kato-rank-four-companions.md). Hence the only possible monomial of total degree below four is $\beta u^2v$. Its coefficient is
\[
\beta=\frac12\int(\log_p x+\log_p y)^2(\log_p x-\log_p y)\,d\mu_\psi.
\]
The normalizing exponential $\exp(u\log_p q/2)$ leaves this coefficient unchanged because all coefficients of lower total degree vanish. For $t=2(p-1)p^m$, one has the two-sample approximation
\[
\langle q\rangle^{t/2}N(2t,0)-N(t,t)
   =t^3\beta\pmod{p^{4(m+1)} W}.
\]
Indeed these two values of $H$ are at $(u,v)=(t,t)$ and $(0,t)$. Every term of degree $n\geq4$ in their integrand expansions is in $p^{4(m+1)}W$, since the logarithms and the normalizing logarithm lie in $p\mathbb Z_p$ and $n(m+1)-v_p(n!)\geq4(m+1)$ for $p=13$. Both samples use the same Hecke weight $1+2t$, so the common $p$-adic period factor can be removed. This isolates the single cubic term left undetermined by axis vanishing and reflection.

## Selmer duality forces the mixed cubic to vanish

Let $K_\infty/K$ be the $\mathbb Z_p^2$-extension, $\Lambda=\mathbb Z_p[[\operatorname{Gal}(K_\infty/K)]]$, and $J$ its augmentation ideal. Use the dual $X$ of the true $\mathfrak p^*$-power Selmer group over $K_\infty$, with the conjugate choice of prime if needed to match the branch. This is the module $X^*(K_\infty)$ of Agboola–Howard. The introduction of that paper identifies the Katz branch through $L(\psi^{-1},0)$ with the branch generating the characteristic ideal of this module after extending coefficients to $W$. Its Proposition 2.4.9, using Perrin-Riou, gives the absence of nonzero pseudo-null submodules for this same **true** Selmer dual. Changes of reciprocity convention only invert Iwasawa variables. [Agboola–Howard, introduction and Proposition 2.4.9](https://aif.centre-mersenne.org/item/10.5802/aif.2206.pdf#page=30)

The specialization $(X/JX)\otimes\mathbb Q_p$ has dimension at least four. The four independent rational points map into the $\mathfrak p^*$-part of the base Selmer group via Kummer theory. This projection preserves their rank: complex conjugation fixes the rational points and interchanges the two CM idempotents, so any $\mathbb Q_p$-linear combination of these points killed by one idempotent is killed by both. The base Selmer group injects into the tower invariants by inflation–restriction, since the $\mathfrak p^*$-power torsion module has no $K_\infty$-invariants. At $\mathfrak p^*$ the ordinary ramified line has tame inertia of order $p-1$, which survives the pro-$p$ extension. The usual Kummer local conditions are preserved by restriction. Dualizing proves the claimed dimension bound.

Now localize at $J$, so $R=\Lambda_J$ is regular local of dimension two with residue field $\mathbb Q_p$. The torsion module $M=X_J$ has no socle. Indeed, a nonzero element of $M$ killed by $JR$ could be lifted to an element of $X$ killed by both generators of $J$ after clearing denominators outside $J$. It would generate a nonzero module supported in codimension at least two. Thus $\operatorname{depth}_R M\geq1$, and Auslander–Buchsbaum gives projective dimension at most one. In a minimal presentation $0\to R^e\xrightarrow{A}R^d\to M\to0$, torsion implies $e=d$, where $d=\dim_{\mathbb Q_p}(X/JX)\otimes\mathbb Q_p$. Every entry of $A$ belongs to $JR$. Its determinant generates the localized characteristic ideal, as seen by evaluating the presentation at each height-one prime, and $\det A\in(JR)^d\subseteq(JR)^4$. [Lean determinant check](../KatzCriticalMoments.lean)

Extending coefficients and completing at the characteristic-zero augmentation preserves this order bound. The substitution from Iwasawa variables to the logarithmic coordinates $u,v$ has invertible linear part over the fraction field of $W$, and the normalizing exponential is a unit. Consequently the **full** Katz series has total order at least four at the central character, including $\beta=0$. In particular the two-sample difference above is divisible by $13^{4(m+1)}$ for all $m$. This uses the two-variable structure of the specific Selmer module. It does not establish a corresponding statement for the complex second derivative.

## A single algebraic sum for all applicable split primes

Shifting into the interior of the critical cone removes the dependence on the interpolation prime. Fix a positive even integer $k$ and take $(a_j,b_j)=((j+1)k,(r+1-j)k)$ for $0\leq j\leq r$. Set $w=1+(r+2)k$ and define the algebraic number
\[
U_{r,k}=\sum_{j=0}^r(-1)^j\binom rj\,a_j!\,q^{b_j}P_{b_j,a_j+1}.
\]
The construction uses only the complex CM lattice and its torsion points. For any good split $p$ such that $p-1\mid k$, put $h=1+v_p(k)$. The associated sum of $p$-adic moments is
\[
\int x^k y^{-k}(y^{-k}-x^k)^r\,d\mu_\psi
\equiv(-k)^r\int\ell^r\,d\mu_\psi\pmod{p^{(r+1)h}W},
\]
because $x^k y^{-k}\equiv1\bmod p^h$. In the embedding at $\mathfrak p$ for which $v_p(\pi_p)=1$, the two subtracted terms in $\mathcal E(a_j,b_j)$ have valuations $b_j$ and $a_j$, both at least $k$. Each individual algebraic term $a_j!q^{b_j}P_{b_j,a_j+1}$ is $p$-integral, since its product with $\mathcal E(a_j,b_j)\Omega_p^w$ is $N(a_j,b_j)$ and the two multiplying factors are units. Thus the interpolation factors can be removed modulo $p^k$ without choosing different algebraic terms at different primes. For $1\leq r\leq3$ the rank-four Selmer bound gives
\[
v_p(\iota_p U_{r,k})\geq\min\{k,(r+1)(1+v_p(k))\}
\]
simultaneously for every such split prime. The same bound holds with the conjugate embedding and the conjugate choice of ordinary branch.

This common sequence is still nonzero for sufficiently large $k$ on the subsequence $4\mid k$. On that subsequence the conductor is fixed, and the rightmost normalized spectral parameter is $1/2+rk/2$. The same gamma-ratio argument as above bounds every completed interior term by the rightmost one, with the leftmost completed term its signed reflection. After the conversion to the algebraic normalization the factor $q^{-jk/2}$ again suppresses all terms except $j=0$. In particular the simultaneous congruences coexist with provable complex nonvanishing of $U_{r,k}$ itself.
