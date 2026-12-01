# Elliptic polylogarithm values on a common cyclotomic progression

Let $E_d:y^2=x^3-d^2x$ with $d=57715$, $K=\mathbb Q(i)$ and $M=4d$. The elliptic polylogarithm gives a common source for the noncentral Newton samples over $\mathbb C$, $\mathbb Q_{13}$ and $\mathbb Q_{29}$. The Hodge and ordinary realizations give different scalar sequences. The exact Euler normalization matters even for the continuity of the ordinary sequence in its weight.

## The Hodge coordinates of the convolution

Use the auxiliary curve $E_0:Y^2=4X^3-4X$ and lattice $\Gamma=\Omega\mathbb Z[i]$. Write $W(r)$ for the signed Gaussian residue weights, $\widehat W(k)=\sum_r W(r)e^{2\pi i k\cdot r/M}$, and $U$ for the real gradient of the signed Green potential on the unit square torus. The operator $B$ has multiplier $2/|k|^2$ on the Fourier support of $U$. In Bannai–Kobayashi–Tsuji notation $e^*_{a,b}(z)=K^*_{a+b}(0,z,b)$ with pairing $\langle v,z\rangle=\exp((v\bar z-z\bar v)/(\Omega^2/\pi))$. For $r=r_1+ir_2$, take $z_r=-i\Omega r/M$. For each integer $j\ge1$ the absolutely convergent series gives
\[
Z_j:=\sum_r W(r)e^*_{-j,j+1}(z_r)
=\Omega^{-2j-1}\sum_{k\ne0}\frac{\overline{k}\,\widehat W(k)}{|k|^{2j+2}}.
\]
The $k_2$ term cancels since $\widehat W$ is even in $k_2$. Inserting the Fourier coefficient of $U$ now gives
\[
(B^jU)(0)=\frac{2^j i\Omega^{2j+1}}{2\pi}Z_j,
\qquad L(E_d,1+j)=-\frac{i2^{j-1}\Omega^{2j+1}}{M}Z_j.
\]
Thus the mixed logarithmic integrals at each positive integer level are a signed linear combination of the Hodge coefficient $\omega\otimes e_{j,j}$ in the torsion polylogarithm. In the coordinates of Theorem A.19, the factor on $e^*_{-j,j+1}$ is $(-1)^j(\Omega^2/\pi)^{-j}$. Theorem 4.23 gives the corresponding syntomic coefficient $-e^{(p)}_{-j,j+1}$ at this same torsion point, before any global Hecke projection or Euler normalization. The source points have order prime to both $13$ and $29$. This identifies a (p)-adic realization of the polylogarithm involved in the complex calculation, independently of the divergent normalized division-grid averages. [Bannai–Kobayashi–Tsuji, Definition 2.4 and Theorems 4.23 and A.19](https://arxiv.org/pdf/0711.1701) · [Complex Fourier and mixed-logarithm formulas](congruent-mixed-log-periods-57715.md#an-inverse-laplacian-from-a-rational-coordinate)

## Hodge and syntomic regulators at fixed Hecke character

Let $c_n$ be Bannai–Kings's Eisenstein class $c_n^1$ in motivic cohomology with coefficients in $M(\psi)(n)$, defined for $n>1$ using the torsion orbit of a primitive point for the Hecke conductor. This uses $E_d$ itself and the CM projection from symmetric degree $2n-3$. It has the following two scalar regulators in their comparison bases. Write $G=G(\epsilon)$ for the fixed tame Gauss sum and $\pi_p=\psi(\mathfrak p)$ in the local embedding where $v_p(\pi_p)=1$. Since $E_d$ is defined over $\mathbb Q$, $\overline\psi(\bar{\mathfrak p})=\pi_p$. Define
\[
\mathcal E_p(n)=\left(1-\frac{\pi_p}{p^n}\right)
                  \left(1-\frac{\pi_p}{p^{2-n}}\right).
\]
The Hodge period is $P_\infty(n)=(-1)^nG L(E_d,n)$ by their Proposition 6.3. Let $P_p(n)$ be the scalar of the syntomic regulator after the Bloch–Kato logarithm in the chosen CM component. The proof of Theorem 6.8 gives the equality before division by $P_p(n)$:
\[
\int_{\mathbb Z_p^\times} w^n\,d\mu^1(w)
=\frac{(-1)^n}{G}(n-1)!\,\mathcal E_p(n)\,P_p(n).
\]
In particular it applies as an identity of scalar regulator values even when nonvanishing has yet to be shown. The quantities $P_\infty(n)$ and $P_p(n)$ are defined by realization in different comparison spaces. The tame Gauss sum is a unit at either ordinary prime. [Bannai–Kings, Definition 3.3, Theorems 6.1 and 6.8, and Proposition 6.3](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B25/pdf/B25_001.pdf)

Choose $h=84$, a multiple of $12$ and $28$ and a unit at both $13$ and $29$. Set $n_j=1+hj$. On this branch $w^{n_j}=w(w^h)^j$ and the Teichmüller factor of $w^h$ is trivial. In the Bannai–Kings construction, Proposition 6.6 pushes the Katz Eisenstein measure forward by $x/y$ with the fixed twist $x^{-1}y$. At $n=1$ the weighted moment is $x^0y^0$ in the conductor component for $\psi$, and variation of $n$ multiplies the integrand by powers of $x/y$. These are the cyclotomic powers through the central CM character (in Katz's infinity-type coordinates they add the same integer to both exponents). Thus $F_p(s)=\int w(w^h)^s\,d\mu^1(w)$ is the ordinary central cyclotomic restriction in the exponent variable, up to the fixed comparison factors. The known $T^4$ times a unit at both primes gives
\[
F_p(0)=0,\qquad v_p(F_p(j))=c_p+4(1+v_p(j))\quad(j\ge1),
\]
where $c_p$ allows a fixed scalar normalization. Here the generator substitution is $T=(1+p)^{\pm hs}-1$ and the valuation follows from $v_p((1+p)^{hj}-1)=1+v_p(j)$. In particular the period scalar $P_p(n_j)$ is nonzero for every $j\ge1$. This nonvanishing on the chosen classes follows from the formula for the scalar itself. [Katz construction and projection, Bannai–Kings §6](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B25/pdf/B25_001.pdf#page=18) · [Ordinary comparison, Banwait Lemma 3.5](https://arxiv.org/html/2609.08431v1#S3.SS2) · [Cyclotomic series at 13](congruent-cyclotomic-jet-57715.md#selmer-consequences-over-every-cyclotomic-layer) · [Cyclotomic series at 29](congruent-sha-57715-p29.md#exact-fourth-coefficient)

For $n>1$, the two subtracted Euler terms have valuations $1-n$ and $n-1$, respectively. Therefore $v_p(\mathcal E_p(n))=1-n$, and
\[
v_p(P_p(n_j))=c_p+4(1+v_p(j))+(n_j-1)-v_p((n_j-1)!).
\]
By Legendre's bound the last two terms grow at least linearly in $j$. Taking $j=j_0+p^m$ proves that the nonzero sequence $P_p(n_j)$ has no continuous extension in the variable $j\in\mathbb Z_p$: it converges to zero along such positive integers tending $p$-adically to any fixed $j_0\ge1$. By contrast the even step $h$ gives $P_\infty(n_j)=-G L(E_d,n_j)\longrightarrow-G$ in the real weight limit. The analytically interpolated ordinary samples are the Euler and factorial normalized values $F_p(j)$, as opposed to the raw regulator coordinates. [Lean valuation bound](../CongruentLogPeriods.lean)

## The same Newton coefficients in both realizations

Use $A_j=L(E_d,1+hj)$ and $F_p(j)$ as the two normalized scalar samples, with $A_0=F_p(0)=0$. Define their signed differences by
\[
D_{m,\infty}=\sum_{j=0}^m(-1)^j\binom mj A_j,\qquad
D_{m,p}=\sum_{j=0}^m(-1)^j\binom mj F_p(j).
\]
Over $\mathbb C$, the formula for $(I-B)^mU$ generalizes to $(I-B^h)^mU$. Along the lattice, replacing $1-2/|k|^2$ by $1-(2/|k|^2)^h$ changes the splitting radius of the summation-by-parts bound from $m^{1/2}$ to $m^{1/(2h)}$. A derivative of order $\ell$ of the resulting multiplier with the gradient factor has a bound
\[
O_{h,\ell}\big(\rho^{-1-\ell}(1+m/\rho^{2h})^\ell e^{-c_hm/\rho^{2h}}\big)
\]
away from the fixed compact low-frequency cutoff. The signed torsion phases are nontrivial. Taking their $\ell$ finite differences and summing over the two-dimensional lattice gives $O_{h,\ell}(m^{(1-\ell)/(2h)})$. This supplies arbitrarily fast polynomial decay and the same Newton convergence argument for the coarser progression. Over $\mathbb Q_p$, the corresponding integrand is $w(1-w^h)^m$, so $D_{m,p}\in p^m\mathcal O$ up to a fixed comparison scalar. The coefficients of $\binom{s}{m}$ have valuation at least $-v_p(m!)$, giving convergence as an analytic series on the $p$-adic unit disk. Binomial summation inside the measure identifies it with $F_p(s)$. [Original Newton estimates](congruent-mixed-log-periods-57715.md#convergent-newton-series-at-the-center) · [Lean binomial identity](../CongruentLogPeriods.lean)

With $H_{m-1}=1+1/2+\cdots+1/(m-1)$ this yields the paired identities
\[
L''(E_d,1)=\frac{2}{h^2}\sum_{m\ge2}\frac{H_{m-1}}m D_{m,\infty},
\qquad 0=\frac{2}{h^2}\sum_{m\ge2}\frac{H_{m-1}}m D_{m,p}\quad(p=13,29).
\]
The second identity uses the exact ordinary order four. The same rational weights thus act on Hodge values and on Euler-normalized syntomic values of the same sequence of fixed-character Eisenstein classes. The two realizations individually give convergence and do not give a common topology on an infinite linear combination of classes in different Tate twists. A comparison carrying the vanishing of this particular infinite weighted sum into the Hodge realization would decide the remaining complex second derivative for $E_d$.

## Failure of the degreewise completion

More concretely, place $c_{n_j}$ in the $j$-th factor of a product of motivic realization spaces, including the ordinary normalization on each factor when using the syntomic coordinates. Fix $j\ge1$ and project the $m$-th Newton summand onto that factor. Its scalar coefficient is
\[
\kappa_{m,j}=\frac{2(-1)^j}{h^2}\frac{H_{m-1}}m\binom mj
=\frac{2(-1)^j}{h^2j}H_{m-1}\binom{m-1}{j-1}.
\]
For real $m\to\infty$ its magnitude grows like a positive constant times $m^{j-1}\log m$, and $A_j$ is nonzero by the Euler product. For either $p$, take $m=p^r+1$. The term $1/p^r$ has unique smallest valuation in $H_{p^r}$, so $v_p(H_{p^r})=-r$. For $j=1$ this gives $v_p(\kappa_{p^r+1,1})=-r$. For fixed $j\ge2$ and $p^r>j-1$,
\[
v_p\binom{p^r}{j-1}=r-v_p(j-1).
\]
Indeed $\binom{p^r}{j-1}=\frac{p^r}{j-1}\binom{p^r-1}{j-2}$, and the latter binomial is a unit since $v_p(p^r-a)=v_p(a)$ for $1\le a<p^r$. Thus $v_p(\kappa_{p^r+1,j})=-v_p(j(j-1))$ for every such $r$. The nonzero normalized syntomic coordinate $F_p(j)$ changes this by a fixed finite constant. In each completion the projected summands fail even to tend to zero. The convergent scalar sums require cancellation across weights at each difference order $m$ before passing to the limit. A comparison through the ordinary product topology, in which every fixed-degree projection is continuous, therefore cannot realize the displayed weighted Newton series.
