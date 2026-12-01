# Exact 13-primary Tate–Shafarevich growth in the mixed CM tower

Let $E:y^2=x^3-57715^2x$, $K=\mathbb Q(i)$, $p=13$, and let $K_\infty/K$ be the unique $\mathbb Z_p^2$-extension. If a finite subextension $F/K$ has Galois group $C_{p^m}\times C_{p^n}$, allowing one exponent to be zero, then
\[
\boxed{v_p\bigl(\#\Sha(E/F)[p^\infty]\bigr)
=8\sum_{j=1}^m\sum_{k=1}^n \varphi(p^{\min(j,k)}).}
\]
The full group, with $m\ge n$, is
\[
\boxed{\Sha(E/F)[13^\infty]\simeq
\bigoplus_{k=1}^n(\mathbb Z/13^{m+n-2k+1}\mathbb Z)^{8\varphi(13^k)}.}
\]
Every cyclic layer has trivial $13$-primary Tate–Shafarevich group. The first genuinely mixed layer has $(\mathbb Z/13)^{96}$, and the second diagonal layer has $(\mathbb Z/13)^{1248}\oplus(\mathbb Z/13^3)^{96}$. The $13$-part of the relative complex BSD quotient agrees with this order, independently of the still unresolved complex analytic order of $E/K$. [Two height directions and nonvanishing](congruent-height-pencil-57715.md) · [Lean count checks](../CongruentMixedSha57715.lean)

## Exact control of the CM Selmer groups

Use one of the two rank-one discrete representations $W=E[\mathfrak p^\infty]$ and write $X$ for the dual of its true Selmer group over $K_\infty$. The other representation is obtained by conjugation. The two-variable main conjecture identifies the characteristic ideal of $X$ with the corresponding Katz branch after adjoining its coefficient ring, and Agboola–Howard show that $X$ has no nonzero pseudo-null submodule. Hence all associated primes contributing to its support have height one. The height calculation gives a unit cyclotomic fourth coefficient and projectively anisotropic homogeneous degree-four reduction. Consequently evaluation of the characteristic generator at any character of exact order $p^a>1$ has valuation $4/\varphi(p^a)$. This equality is unchanged by a unit, also after extending coefficients. [Agboola–Howard, Theorem 2.4.7 and Proposition 2.4.9](https://web.math.ucsb.edu/~agboola/papers/bisi_aif_2006.pdf#page=30) · [Katz character valuations](congruent-height-pencil-57715.md#all-directions-of-the-katz-function-and-fixed-weight-twists)

For every finite subextension $F$, and also for any intermediate $\mathbb Z_p$-extension, restriction identifies the true Selmer group with the $\operatorname{Gal}(K_\infty/F)$-invariants. Here one can remove the usual finite control errors by checking the local conditions. Globally $W(K_\infty)=0$ because the ordinary ramified line has nontrivial tame inertia of order $p-1$, preserved in the pro-$p$ tower. Thus inflation–restriction gives an isomorphism on global cohomology. At the prime where $W$ is unramified, its residual Frobenius has value $a_{13}\equiv7\ne1$. The unramified residual character remains nontrivial over any pro-$p$ extension, so local inflation–restriction gives an injection, as needed for the zero local condition there. At the prime where $W$ is ramified the local condition is the divisible subgroup of $H^1$; this is all of $H^1$ at each finite layer. Indeed the local dual line is the unramified nonanomalous line just considered, so local Tate duality gives $H^2(F_v,T)=0$ for the lattice $T$ of $W$. The map $H^1(F_v,T\otimes\mathbb Q_p)\to H^1(F_v,W)$ is therefore onto and its image is divisible. At places away from $p$ the true condition is unramified. At good primes this follows because Frobenius has no eigenvalue one on the rational representation, so the unramified condition on $W$ is itself zero. At bad primes each CM line has nontrivial finite inertia of order prime to $p$, hence has no inertia invariants. The tower is unramified away from $p$, so the inertia group testing the local condition at such a place is unchanged on passage up the tower. These observations give exact descent of the local conditions and the claimed isomorphism. For an infinite intermediate field the same statement follows by direct limits, or the same cohomology argument. [Agboola–Howard, finite local conditions in §1.1 and control in §2.4](https://web.math.ucsb.edu/~agboola/papers/bisi_aif_2006.pdf#page=7)

## Integral matrix presentation

Choose $T$ cyclotomic and $S$ anticyclotomic in $\Lambda=\mathbb Z_p[[T,S]]$. Exact control and the previously established trivial $13$-primary Tate–Shafarevich group in all cyclotomic layers over $K$ give $X/SX\simeq\mathbb Z_p^4$, on which $T$ acts trivially. The submodule $X[S]$ vanishes. If it did not, an associated prime of $X$ would contain $(S)$. It must have height one, hence equal $(S)$, which is excluded by nonvanishing of the cyclotomic restriction of the characteristic series. Lift a basis of $X/SX$ to $X$. Successive $S$-adic approximation gives a surjection $\mathbb Z_p[[S]]^4\to X$, since this finite $\Lambda$-module is $S$-adically complete. If a relation lies in the kernel, its coefficient vector is divisible by $S$ by independence of the reductions. Divide the relation by $S$ using $X[S]=0$ and iterate. Separatedness gives independence. Thus $X$ is free over $\mathbb Z_p[[S]]$ of rank four. The action of $T$ is a matrix $A(S)$ with $A(0)=0$, and $X$ has the integral presentation
\[
X=\operatorname{coker}(TI-A(S)).
\]
For example, this presentation follows by replacing $T^k$ by $A(S)^k$ using the difference of powers and converging in the $(T,S)$-adic topology. Its determinant is a characteristic generator, as one sees at height-one localizations. [Cyclotomic Selmer group over $K$](congruent-cyclotomic-jet-57715.md#selmer-consequences-over-every-cyclotomic-layer)

One can now use any integral basis of the two-variable Galois group. For a primitive quotient to $\mathbb Z_p$, substitute $T=(1+t)^a-1$, $S=(1+t)^b-1$ in the matrix presentation, where $(a,b)$ is primitive. The resulting matrix is divisible by $t$. After dividing by $t$, its constant determinant modulo $p$ is the initial homogeneous polynomial on $(a,b)$ and is nonzero by anisotropy. Thus this matrix after division is invertible over $\mathbb Z_p[[t]]$, and the specialized module is $\mathbb Z_p^4$ with trivial action. In particular every one-variable quotient has the same form as the cyclotomic one. Applying the freeness argument with another choice of $S$ proves the same integral matrix presentation in any pair of Galois coordinates. Smith normal form for the subgroup defining $F$ now lets us assume that $F$ is cut out by $(1+T)^{p^m}-1$ and $(1+S)^{p^n}-1$ in the chosen coordinates.

## The finite calculation

Put $g_n(S)=(1+S)^{p^n}-1$ and $f_m(A)=(I+A)^{p^m}-I$. Exact control identifies the finite Selmer dual with the cokernel of $f_m(A(S))$ on $(\mathbb Z_p[[S]]/g_n)^4$. Its image lies in the augmentation ideal as $A(0)=0$. The augmentation splitting gives a copy of $\mathbb Z_p^4$ in the quotient. Under multiplication by $S$, the augmentation ideal itself identifies with $(\mathbb Z_p[[S]]/(g_n/S))^4$. The other quotient is therefore the cokernel of $C_m(S)=f_m(A(S))/S$ on this finite free $\mathbb Z_p$-module. The determinant is nonzero by the finite-character calculation below, so this quotient is precisely the torsion part. It accounts for the order of the corresponding CM part of $\Sha$ by the Kummer sequence and rank four on the given CM line.

Over characteristic zero, evaluate the determinant at the nontrivial roots $S=\xi-1$ of $g_n$. For $\xi$ of exact order $p^k$,
\[
\det C_m(\xi-1)=
\frac{\prod_{\zeta^{p^m}=1}\det((\zeta-1)I-A(\xi-1))}{(\xi-1)^4}.
\]
Any harmless sign is a unit. This is the factorization of the polynomial $(1+x)^{p^m}-1$ applied to the matrix. The $\zeta=1$ determinant has valuation $4/\varphi(p^k)$ and cancels the valuation of the denominator. Each remaining pair with $\zeta,\xi$ of respective orders $p^j,p^k$ contributes $4/\varphi(p^{\max(j,k)})$. Multiplicity then gives $4\varphi(p^{\min(j,k)})$ per pair of orders. Adding the other CM line proves the boxed formula. When $m=n=r$ it simplifies to
\[
8\left(\frac{14(13^r-1)}{12}-2r\right).
\]
The first three diagonal exponents are $96,1536,20448$.

## The elementary divisors

Write $D(S)=A(S)/S$. Its characteristic polynomial modulo $(p,S)$ is irreducible, since it is the dehomogenization of the degree-four initial determinant and irreducibility is unchanged by the choice of axes. A lift of any nonzero residue vector is cyclic for $D(S)$: its first four iterates form a basis by reduction modulo $(p,S)$. Thus $X$ is free of rank one over $\mathbb Z_p[[S]][D(S)]$. This is finite étale of degree four since the residue polynomial is separable, so the algebra is $\mathcal O[[S]]$ for $\mathcal O$ the unramified degree-four extension of $\mathbb Z_p$. Under this identification $A(S)$ acts by multiplication by $a(S)=S d(S)$ with $d(0)\bmod p\notin\mathbb F_p$.

Put $H_n=g_n(S)/S$ and $J_m=g_m(a(S))/S$, where $g_r(x)=(1+x)^{p^r}-1$. The torsion cokernel on this line is the cokernel of multiplication by $J_m$ on $\mathcal O[[S]]/(H_n)$. If $m\ge n$, then $J_n$ vanishes in this ring modulo $p$, because $H_n\equiv S^{p^n-1}\bmod p$. In the binomial expansion taking $g_{m+1}(a)$ from $g_m(a)$, divide first by $S$ and factor $pJ_m$. The remaining factor is a unit congruent to $1\bmod p$, since $SJ_m\in p(\mathcal O[[S]]/(H_n))$ and $p\ge3$. Thus the elementary exponents at $(m,n)$ are the exponents at $(n,n)$ shifted by $m-n$.

For the diagonal recursion write $H=H_{n-1}$, $J=J_{n-1}$ and $q=p^{n-1}-1$. The binomial identity gives
\[
H_n=pHu+S^{p-1}H^p,\qquad J_n=pJv+S^{p-1}J^p,
\]
where $u$ and $v$ have constant term one. Take $e=d^{p^{n-1}}$, so $J=eH+pZ$ for some $Z\in\mathcal O[[S]]$. The difference $J^p-e^pH^p$ is divisible by $p^2$. Consequently the series
\[
B=(J_n-e^pH_n)/p=Jv-e^pHu+S^{p-1}(J^p-e^pH^p)/p
\]
reduces to $S^q$ times a unit modulo $p$, since the constant term of $ev-e^pu$ reduces to $\overline{d(0)}^{p^{n-1}}-\overline{d(0)}^{p^n}\ne0$. The quotient by $B$ is free of rank $q$ over $\mathcal O$. There $H$ is divisible by $p$, so $H_n$ is $pH$ times a unit. Modulo $H$ one has $J=pZ$ and $B=J(v+p^{p-2}S^{p-1}Z^{p-1})$, so $(B,H)=(J,H)$.

Multiplication by $B$ on the quotient by $H_n$ has the same cokernel as multiplication by $H_n$ on the quotient by $B$. The latter is multiplication by $pH$ up to a unit, on a free module of rank $q$, and the cokernel of $H$ there is the previous diagonal cokernel by $(B,H)=(J,H)$. On the larger free module of rank $p^n-1$ the other $p^n-p^{n-1}$ elementary exponents of multiplication by $B$ are zero. Multiplication by $J_n$ on that module is multiplication by $pB$, so the previous diagonal exponents increase by two and the other $p^n-p^{n-1}$ exponents become one. This includes $n=1$, when $q=0$. Induction gives $2(n-k)+1$ with multiplicity $p^k-p^{k-1}$ over $\mathcal O$. The off-diagonal shift and the two degree-four CM lines give the displayed group decomposition. Its order also follows by counting each $\varphi(p^k)$ once for each pair of positive indices whose minimum is $k$, giving precisely $m+n-2k+1$ occurrences.

## Relative complex leading coefficient at 13

Write $L^*(E/F,1)$ for the complex leading coefficient at the actual analytic order. For a fixed minimal differential let $C_F$ be the product of the local Tamagawa numbers and $\Omega_F$ the product of the complex periods. Set
\[
Q_F=\frac{L^*(E/F,1)\,\#E(F)_{\mathrm{tors}}^2\,\sqrt{|\Delta_F|}}
{\operatorname{Reg}_F(E)\,C_F\,\Omega_F}.
\]
The actual analytic order is constant in the tower because all the nontrivial character twists have nonzero central values. The arithmetic rank is eight and the whole Mordell–Weil group is unchanged, so the regulator over $F$ is $[F:K]^8$ times the regulator over $K$ in the unnormalized global-height convention. The torsion and Tamagawa factors do not affect the relative valuation at $13$. The curve is good at $13$ and the remaining base changes are unramified at the bad primes, which have potentially good reduction and geometric component groups of order at most four. The same differential is minimal, and the complex periods are powers of the original period. [Arithmetic rank and no new points](congruent-height-pencil-57715.md#the-mordellweil-group-in-the-full-two-variable-tower) · [BSD normalization, Dokchitser–Dokchitser, §2](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=6)

For clarity the local factors in the interpolation step can be tracked before taking products. In the weight-one CM normalization the Katz formula for the twist by $\eta$ evaluates the period-normalized central Hecke value times the Gauss sum at the chosen ordinary prime, up to $13$-adic units. If the local finite character has conductor $p^c$, the extra scalar in Bannai–Kobayashi's Gauss normalization is $\phi'(\mathfrak p)^c/p^c$, where $\phi'$ removes that component via a norm character. Its valuation is zero, since $\psi(\mathfrak p)$ has valuation one at this embedding and the additional unramified finite-order value is a root of unity. If the local character is unramified the Gauss sum is one. Any retained factors at the two split primes are units by the ordinary nonanomaly $\alpha\equiv7\bmod13$: at a place where the twist is unramified they reduce to the untwisted factors since $\eta$ has $13$-power order. At a ramified place the corresponding Euler factor is absent. The algebraic period scales in this formula are units at $13$ as well. Thus the valuation of the Gauss-normalized algebraic critical value is $4/\varphi(\operatorname{ord}\eta)$. [Bannai–Kobayashi, Theorem 3.11 and cyclotomic check in Corollary 3.12](https://arxiv.org/pdf/math/0610163#page=44)

In Artin's factorization of $L(E/F,s)$ both CM characters occur. Conjugation of ideals replaces the second character's finite twist by $\eta^c$, interchanging the conductor exponents at $\mathfrak p$ and $\bar{\mathfrak p}$. Pairing inverse characters makes the two sets of Gauss sums contribute a factor $p^{\frac12\sum_{\eta}(c_\mathfrak p(\eta)+c_{\bar{\mathfrak p}}(\eta))}$. This is exactly the $13$-part of the square root of the relative discriminant in the BSD normalization, by conductor–discriminant. The period- and Gauss-normalized products are algebraic; the remaining period conversion between a square CM lattice and its complex Néron period uses only powers of two, so it is a unit at $13$. It follows that $Q_F/Q_K$ is algebraic and that
\[
v_{13}(Q_F/Q_K)
=8\sum_{\eta\ne1}\frac1{\varphi(\operatorname{ord}\eta)}-8(m+n)
=8\sum_{j=1}^m\sum_{k=1}^n\varphi(13^{\min(j,k)}).
\]
The subtraction is the regulator scaling. The characters with just one nontrivial component contribute exactly $m+n$ to the sum, giving the last equality. This agrees with the independent Selmer calculation for every mixed layer. The ratio cancels the untwisted complex leading coefficient, so the agreement leaves its absolute denominator and the untwisted second derivative unresolved. [Conductor–discriminant formula](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=111)
