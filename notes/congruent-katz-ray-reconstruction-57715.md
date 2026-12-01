# Reconstruction from phase-weighted central values

Let \(E=E_{57715}\), \(d=57715\), and let \(\psi\) on \(K=\mathbb Q(i)\) be the Hecke character of \(E\) of infinity type \((1,0)\). Write \(L_w(s)=L(\bar\psi^w,s)\) and \(\xi(\mathfrak a)=\bar\psi(\mathfrak a)/\sqrt{\mathrm N\mathfrak a}\), on ideals prime to \(2d\). Fix \(48\mid B\) and write \(w_j=1+Bj\), \(s_j=(w_j+1)/2\). The conductor and positive functional-equation sign on this progression are as in the [unweighted central average](katz-central-angular-average.md). The fixed conductor scale is \(A=\sqrt{\operatorname{cond}(E)}/(2\pi)\). The words primitive ideal below mean that a Gaussian generator has relatively prime real and imaginary coordinates.

Set \(D_d(u)=L(\chi_4,u)\prod_{\ell\mid d}(1-\chi_4(\ell)\ell^{-u})\) and \(C_d=D_d(1)=12288\pi/57715>0\). For a primitive ideal \(\mathfrak v\) prime to \(2d\), put \(n_{\mathfrak v}=\mathrm N\mathfrak v\) and \(\gamma_{\mathfrak v}=\xi(\mathfrak v)^B\). Then

\[
\lim_{J\to\infty}\frac1J\sum_{j=J}^{2J-1}
  \gamma_{\mathfrak v}^{-j} L_{w_j}(s_j)
=\frac{2C_d\,\xi(\mathfrak v)}{\sqrt{n_{\mathfrak v}}}.
\tag{1}
\]

The limit is nonzero for every such ideal, including non-real Gaussian rays. It determines both \(n_{\mathfrak v}\) and \(\xi(\mathfrak v)\) from its magnitude and phase. The error in (1) is \(O_B(J^{-\eta_B})\), for some \(\eta_B>0\), uniformly for \(n_{\mathfrak v}\le(\log J)^2\) and large \(J\).

## Isolating a primitive ray

For a Gaussian generator \(u=a+bi\) with odd norm, its primary associate is chosen by \(a\) odd, \(b\) even and \(a+b\equiv1\bmod4\). The value \(\xi\) is \(\bar u/|u|\) times the quadratic twist sign on the ideal. For a real positive integer \(m\) prime to \(2d\), \(\xi((m))=\chi_4(m)\). This follows by taking signed primary generator \(\chi_4(m)m\), and the twist at norm \(m^2\) is one. Every ideal prime to \(2d\) is uniquely \((m)\mathfrak v\) with \(m\ge1\) and \(\mathfrak v\) primitive, by taking the positive gcd of the Gaussian coordinates.

The \(\gamma_{\mathfrak v}\) for distinct primitive ideals are distinct. If two are equal then the quotient of the directions of their Gaussian generators is a root of unity \(\rho\). Its square lies in \(\mathbb Q(i)\), since the quotient of the two unnormalized generators is Gaussian rational and its squared absolute value is rational. The roots of unity in \(\mathbb Q(i)\) are \(1,-1,i,-i\). Thus the directions differ by a multiple of \(\pi/4\). For an odd multiple of \(\pi/4\), the rotated slope comes from the coordinates \(a-b,a+b\), up to signs and permutation. Both are odd, and proportionality to a pair of opposite parity would contradict the cross-product equality modulo 2. For an even multiple of \(\pi/4\), primitivity makes the generators unit associates. If \((a,b)\) and \((c,e)\) are collinear primitive vectors, Bézout coefficients \(r,s\) with \(ra+sb=1\) show \((c,e)=(rc+se)(a,b)\), and primitivity forces the multiplier to be \(1\) or \(-1\). This proves the claimed injectivity. [Gaussian coefficient model](congruent-rank-four-57715.md#independent-fourier-enclosure) · [Lean checks of parity and primitive collinearity](../KatzRayResonance.lean)

At the center, the reflection formula simplifies to the exact sum

\[
L_{w_j}(s_j)=2\sum_{(\mathfrak a,2d)=1}
  \frac{\xi(\mathfrak a)^{1+Bj}}{\sqrt{\mathrm N\mathfrak a}}\,
  Q_{s_j}(\mathrm N\mathfrak a/A),\qquad
Q_s(x)=\frac{\Gamma(s,x)}{\Gamma(s)}.
\]

The signs and normalization follow by splitting the completed Mellin integral and using its positive functional equation. For a sufficiently large constant \(c_B\), the sum may be truncated at norm \(c_BJ\) with exponential error, since \(Q_s(x)\le 2^s e^{-x/2}\) for positive real \(s,x\). The number of Gaussian ideals of norm at most \(Y\) is \(O(Y)\). On the truncated sum, \(Q_{s_j}(x)\) is bounded by one and nondecreasing in \(j\) because \(s_j\) increases through integers. Summation by parts therefore bounds the contribution of each ideal \((u)\) to the phased average by

\[
\frac{O(1)}{|u|}\min\!\left(1,\frac{1}{J|1-\xi((u))^B/\gamma_{\mathfrak v}|}\right).
\]

On the matching ray the phase factor cancels exactly, and the ideals are precisely \((m)\mathfrak v\). Their full contribution is

\[
\frac{2\xi(\mathfrak v)}{\sqrt{n_{\mathfrak v}}}\,
\frac1J\sum_{j=J}^{2J-1}
\sum_{(m,2d)=1}\frac{\chi_4(m)}m\,Q_{s_j}(n_{\mathfrak v}m^2/A).
\]

For \(m\le J^{1/4}\) and \(n_{\mathfrak v}\le(\log J)^2\), one has \(1-Q_{s_j}(n_{\mathfrak v}m^2/A)\le (n_{\mathfrak v}m^2/A)^{s_j}/\Gamma(s_j+1)\), which decays uniformly faster than any power of \(J^{-1}\). On \(m>J^{1/4}\) the coefficients multiplying the periodic sign \(\chi_4(m)\mathbf1_{(m,2d)=1}\) are decreasing to zero. That sign sequence has bounded partial sums, so the tail is \(O_d(J^{-1/4})\) uniformly. The same tail bound holds for the series defining \(C_d\).

For the other rays, let \(v\) be the primary generator of \(\mathfrak v\) and pass from \(u\) to the Gaussian integer \(u'=\bar v u\). The resonant lines in these coordinates have fixed directions through \(B\)-th roots of unity. Write \(R'=|v|\sqrt{c_BJ}\). Apart from points on the lines, which were already included in the matching contribution, the summand is bounded by \(O_B(|v|/|u'|)\min(1,|u'|/(J\rho))\) where \(\rho\) is the distance to a nearest resonant line. Enlarging the sum to the whole Gaussian lattice inside radius \(R'\) gives an upper bound. With \(\delta=J^{-1/4}\), dyadic strips of width at least \(\delta\) contribute \(O_B(|v|R'(\log(R'/\delta)+\delta^{-1})/J)\). This uses that a strip of width \(t\) intersects \(O(R'(1+t))\) unit lattice squares within the disk.

For \(\rho<\delta\), a rational-slope line contains no off-line points in the strip for large \(J\). For an irrational algebraic slope of degree \(D\), the elementary Liouville bound is \(\|h\beta\|\gg_\beta h^{-(D-1)}\) for positive integers \(h\). Hence distinct lattice points in the strip are horizontally separated by at least a constant times \(H=J^{1/(8(D-1))}\). The same bound relative to the origin shows the strip contains no nonzero lattice point up to a constant times \(H\). Equal horizontal coordinates cannot occur for distinct points in a sufficiently thin strip. In each dyadic radial shell of size \(R''\ge cH\), there are \(O_B(R''/H+1)\) such points, each with weight at most \(O_B(|v|/R'')\). Their total is \(O_B(|v|(1+\log R')/H)\). The slopes are fixed once \(B\) is fixed. All these errors are bounded by a fixed negative power of \(J\) for \(|v|\le\log J\). This proves (1) with the stated uniformity. [Geometric sum and the unphased strip calculation](katz-central-angular-average.md)

## A single complex limit at fixed weight

For \(|z|<1/2\), define the weight-one split Mellin kernel

\[
W_z(n)=n^{-1/2-z}Q_{1+z}(n/A)
 + A^{-2z}\frac{\Gamma(1-z)}{\Gamma(1+z)}
             n^{-1/2+z}Q_{1-z}(n/A).
\]

Let \(\mathcal P\) be the primitive ideals prime to \(2d\). Define a family of bounded weights on \(j\in\mathbb Z\) by the uniformly convergent sums

\[
C_{\mathfrak v}(z)=\frac{\sqrt{n_{\mathfrak v}}}{2C_d}
  \sum_{(m,2d)=1}\chi_4(m) W_z(n_{\mathfrak v}m^2),
\qquad
\Phi_{B,z}(j)=\sum_{\mathfrak v\in\mathcal P}
                  C_{\mathfrak v}(z)\gamma_{\mathfrak v}^{-j}.
\]

On compact \(z\)-sets in the disk, \(W_z(n)=O(e^{-n/(2A)})\) by the defining incomplete gamma integral. Thus \(C_{\mathfrak v}(z)=O(e^{-n_{\mathfrak v}/(4A)})\), uniformly on compact sets. There is the locally uniform identity

\[
\boxed{
L(E,1+z)=\lim_{J\to\infty}
   \frac1J\sum_{j=J}^{2J-1}\Phi_{B,z}(j)L_{w_j}(s_j).
}
\tag{2}
\]

Indeed, \(L_{w_j}(s_j)=O_B(\sqrt J)\) in the averaging interval by the truncated central formula and the lattice count. The part of \(\Phi_{B,z}\) with \(n_{\mathfrak v}>(\log J)^2\) therefore vanishes uniformly after averaging, by its exponential decay. On the other part use (1) with its uniform power-saving error and the uniform bound on \(\sum_{\mathfrak v}|C_{\mathfrak v}(z)|\). The surviving terms sum to \(\sum_{\mathfrak a}\xi(\mathfrak a)W_z(\mathrm N\mathfrak a)\), by the unique primitive decomposition and \(\xi((m))=\chi_4(m)\). This is exactly the split Mellin formula in weight one. Cauchy's formula applied to (2) now gives

\[
L''(E,1)=\lim_{J\to\infty}
   \frac1J\sum_{j=J}^{2J-1}
       \left.\partial_z^2\Phi_{B,z}(j)\right|_{z=0} L_{w_j}(s_j).
\tag{3}
\]

Conjugating ideals pairs conjugate frequencies with the same \(C_{\mathfrak v}\). The weights in (3) are thus real and uniformly bounded in \(j\). These formulas use only central values in the varying weight along the given progression. The weight in the limit is explicit from the fixed weight-one kernel and the Gaussian directions.

## Separating phases that are units at fixed split primes

Take a finite set \(S\) of good split primes. The phases in (2) and (3) can all be chosen algebraic units at every embedding above \(S\). For this, write each primitive ideal uniquely as \(\mathfrak v\mathfrak b\) with \(n_{\mathfrak v}\) prime to \(S\) and \(\mathfrak b\) supported above \(S\). Both are primitive. At each \(p\in S\), \(\mathfrak b\) can have a power of either prime above \(p\), since having both would make \(p\) a rational common divisor. Sum over these \(\mathfrak b\) in the coefficient of \(\gamma_{\mathfrak v}^{-j}\), using

\[
C^S_{\mathfrak v}(z)=\frac{\sqrt{n_{\mathfrak v}}}{2C_d}
 \sum_{\mathfrak b}\xi(\mathfrak b)
 \sum_{(m,2d)=1}\chi_4(m)\,
     W_z(n_{\mathfrak v}\mathrm N\mathfrak b\,m^2).
\]

The same exponential coefficient bound follows by summing over all Gaussian ideals \(\mathfrak b\), and the proof of (2) applies to these coefficients. Each retained \(\xi(\mathfrak v)\) is a unit at \(S\), as its numerator is an algebraic integer with absolute norm prime to \(S\) and its denominator is \(\sqrt{n_{\mathfrak v}}\). This gives the same fixed-weight second derivative with the omitted local phases accounted for in the kernel.

For example \(\mathfrak v=(5+4i)\), with norm 41, is allowed at \(S=\{13,29\}\). Its twist sign is \(-1\), since the four values for \(5,7,17,97\) are \(1,-1,-1,-1\). Its phase-weighted complex average is \(2C_d(-5+4i)/41\). The Katz-normalized algebraic central values \(V_{w_j}\) for this progression have arbitrarily deep uniform \(p\)-adic divisibility at \(13\) and \(29\) by choosing \(B\) sufficiently divisible, as in the unweighted calculation. The phase in this example preserves that divisibility term by term, and also after averaging if \(J\) is prime to \(13\cdot29\). More generally the same applies to any fixed finite combination of retained phases with \(S\)-integral algebraic coefficients. Equation (3) uses the ordinary complex \(L_{w_j}(s_j)\) and coefficients from the incomplete gamma kernel. A comparison of its infinite weight with the arithmetic normalization of \(V_{w_j}\) remains missing. The ray recovery and fixed-weight identity leave the exact vanishing for \(E_{57715}\) open. [Algebraic interpolation and divisibility](katz-central-angular-average.md#the-surviving-axis-and-divisibility)

## A natural boundary for the algebraic central samples

For \(G_B(Z)=\sum_{j\ge0} L_{w_j}(s_j)Z^j\), equation (1) yields the full Cesàro limit for the phased coefficients by partitioning a prefix recursively into dyadic blocks. A block of size \(J\) has error \(O_B(J^{1-\eta_B})\) in its sum. The errors sum to \(o(J)\) after taking \(0<\eta_B<1/2\), including the odd endpoint contributions \(O_B(\sqrt{J+1})\). The Abel theorem for Cesàro means then gives

\[
\lim_{r\to1^-}(1-r)G_B(r/\gamma_{\mathfrak v})
=\frac{2C_d\xi(\mathfrak v)}{\sqrt{n_{\mathfrak v}}}.
\]

If \(S_N\) is the sum of the first \(N\) phased coefficients, the left side is the limit of \((1-r)^2\sum_{N\ge1}S_N r^{N-1}\). Replacing \(S_N\) by \(N\) times the limit introduces an error tending to zero by convergence of \(S_N/N\) and \((1-r)^2\sum_{N\ge1}N r^{N-1}=1\).

The phases are dense on the unit circle, even with the restrictions at the finite set \(S\). Given a finite real slope \(t\), take arbitrarily large odd primes \(a\) prime to \(2d\) and \(S\). Choose \(b\) a multiple of \(4d\prod_{p\in S}p\) within a bounded distance of \(at\), and add one multiple if \(a\mid b\). Then \((a,b)\) is primitive, its norm is prime to \(2d\) and \(S\), and its slope tends to \(t\). Taking the \(B\)-th power makes the phase independent of the choice of Gaussian associate and of the twist sign. The \(B\)-th powers of those ray directions are dense. Since the radial limit above is nonzero, \(G_B\) is unbounded approaching each corresponding boundary point. It has radius one by the coefficient bound and these singularities. The dense singularities make that circle a natural boundary.

Put \(\kappa=f_0/\Omega_\infty\) in the complex Katz normalization and \(\theta=\kappa^B(2\pi/\sqrt{|d_K|})^{B/2}\). For the algebraic numbers \(V_w\) above, \(V_{w_j}/(Bj/2)!=\kappa\theta^j L_{w_j}(s_j)\). Thus the series with these algebraic coefficients has the natural boundary \(|Z|=|\theta|^{-1}\) at the complex embedding. It also has a computable radius at each good split \(p\) for which \(B\) is sufficiently divisible. The exact local valuation formula for \(V_{w_j}\) along the nonzero Katz restriction gives \(v_p(V_{w_j})=O_{p,B}(1+\log j)\) for \(j\ge1\). Legendre's factorial formula then yields

\[
\lim_{j\to\infty}j^{-1}v_p\!\left(V_{w_j}/(Bj/2)!\right)
=-\frac{B}{2(p-1)}.
\]

The \(p\)-adic radius is \(p^{-B/(2(p-1))}\). The exact Katz zero order enters the sublinear term in the coefficient valuations and leaves the radius unchanged. [Exact local valuation and complex Katz normalization](katz-central-angular-average.md#the-surviving-axis-and-divisibility)

In particular, these algebraic central coefficients satisfy no eventual finite linear recurrence with polynomial coefficients in the index. Such a recurrence would make the generating function D-finite, and the resulting linear differential equation would continue its germ through every boundary point away from the finitely many zeros of the leading coefficient.

## Exact ordinary averages with the same phases

Use \(S=\{13,29\}\), \(J=(13\cdot29)^n\), and \(D=B/2\). For \(p\in S\), let \(F_p(t)\) be the central Katz moment of \(\exp(t(\log_p x-\log_p y))\). Its expansion starts at \(c_{4,p}t^4\), with \(c_{4,p}\ne0\), by the two-variable ordinary height calculation in the CM direction. In Banwait's normalization the interpolation identity on \(t=Dj\) is

\[
F_p(t)=\Omega_p^{1+2t}\left(1-\frac{\pi_p^{2t+1}}{p^{t+1}}\right)^2\iota_p V_{1+2t},
\qquad v_p(\pi_p)=1 .
\]

Here \(\Omega_p\) is a unit in the completed maximal unramified extension and \(\pi_p\) is the nonunit Frobenius. Enlarge \(B\) to kill the Teichmüller parts of \(\Omega_p^B\) and the chosen phase, that is, take \(B\) divisible by the orders of the relevant residues. In the averaging window the Euler factor differs from one by a term of valuation at least \(DJ\), which still tends to infinity after division by \(J\). Consequently \(\iota_p V_{w_j}\) can be replaced in the average by \(\Omega_p^{-1}e^{-2Dj\log_p\Omega_p}F_p(Dj)\) with error tending to zero. [Katz interpolation, Lemma 6.5](https://arxiv.org/html/2609.08431v1#S6.SS3) · [Exact order in the CM direction at 13 and 29](congruent-log-norm-measures-57715.md#bounded-measures-on-the-étale-line)

For an analytic function \(H(u)=\sum_{\nu\ge0}h_\nu u^\nu\) with coefficients tending to zero in the \(p\)-adic norm, the limit of \(J^{-1}\sum_{j=J}^{2J-1}H(j)\) is \(\sum_{\nu\ge0}h_\nu B_\nu\), where \(B_\nu\) denotes the Bernoulli number with \(B_1=-1/2\). For monomials the result follows from the Bernoulli-polynomial formula for the sum of powers, on substituting \(J\) and \(2J\) and taking \(J\to0\) \(p\)-adically. To interchange the limit and the series, the normalized monomial averages have valuation at least \(-1\), uniformly in \(\nu,J\). Indeed for \(a=v_p(J)\ge1\), the unnormalized sums reduced modulo \(p^{a-1}\) are multiples of the block sum over a full residue system modulo \(p^{a-1}\), with multiplier divisible by \(p\). By induction from \(a=1\), the block sum modulo \(p^a\) is divisible by \(p^{a-1}\). This proves the uniform bound also for \(J=(13\cdot29)^n\).

Take \(\mathfrak v=(5+4i)\), \(\xi=\xi(\mathfrak v)\), \(\gamma=\gamma_{\mathfrak v}\), and an integer \(r\ge0\). Use the fixed finite phase polynomial \(T_r(j)=(\gamma^{-j}+\gamma^j-2)^r\). With \(t=Dj\), this is \((e^{-2t\log_p\xi}+e^{2t\log_p\xi}-2)^r\) at both split primes. The logarithm is nonzero because the algebraic unit \(\xi\) at these embeddings is no root of unity. In fact \(\xi^2=(9-40i)/41\in\mathbb Q(i)\) is no Gaussian root of unity. The analytic function

\[
F_p(t)e^{-2t\log_p\Omega_p}
      (e^{-2t\log_p\xi}+e^{2t\log_p\xi}-2)^r
\]

has order \(4+2r\) and leading coefficient \(c_{4,p}4^r(\log_p\xi)^{2r}\). Its monomial integrals in the preceding average are multiplied by \(D^\nu B_\nu\). Hence, writing

\[
A_{p,r}(B)=\lim_{n\to\infty}
 \frac1J\sum_{j=J}^{2J-1} T_r(j)\,\iota_p V_{w_j},
\]

the first term of \(A_{p,r}(B)\) in \(D\) is

\[
\Omega_p^{-1} c_{4,p}4^r(\log_p\xi)^{2r}
    B_{4+2r} D^{4+2r}.
\]

The error has strictly larger valuation for \(v_p(D)\) sufficiently large, for any fixed \(r\). Indeed the analytic power series converges on a disk containing \(p\mathbb Z_p\), its coefficients after substituting \(t=Du\) tend to zero, and \(\nu\mapsto v_p(B_\nu)\) is bounded below by \(-1\) by the monomial averaging bound. Since the even Bernoulli number \(B_{4+2r}\) is nonzero, the exact valuation for deep \(B\) is

\[
v_p(A_{p,r}(B))=(4+2r)v_p(D)
 +v_p\big(c_{4,p}4^r(\log_p\xi)^{2r} B_{4+2r}\big).
\]

For the complex central values, the same polynomial \(T_r(j)\) has a nonzero limiting average for every \(r\). For a phase power \(h\ge1\), the corresponding primitive ideal is \(\mathfrak v^h\), of norm \(41^h\), since \(\mathfrak v\) is one prime above 41. Negative powers use the conjugate prime. Equation (1) gives \(2C_d\lambda^h\) for the mode \(\gamma^{-hj}\), where \(\lambda=\xi/\sqrt{41}=(-5+4i)/41\), and conjugate coefficients for the negative modes. These are the Fourier moments of the positive Poisson kernel \(P_\lambda(\theta)=(1-|\lambda|^2)/|e^{i\theta}-\lambda|^2\). Therefore

\[
\lim_{n\to\infty}\frac1J\sum_{j=J}^{2J-1}T_r(j)L_{w_j}(s_j)
=2C_d\int_0^{2\pi}(2\cos\theta-2)^r P_\lambda(\theta)\,\frac{d\theta}{2\pi}.
\]

It has sign \((-1)^r\) and is independent of \(B\). For \(r=1\) it equals \(-184C_d/41\), while the ordinary leading expression involves \(D^6B_6\). Thus fixed finite phase polynomials produce arbitrarily large ordinary averaging orders while keeping a nonzero, explicitly determined complex average of the corresponding central samples. Arithmetic control of the specific weight in (3) would need further information beyond such orders.
