# The complex second derivative as a limit of modular-symbol averages

Let $f(z)=\sum_{m\ge1}a_m e(mz)$ be the rational weight-two newform of 234446.a1, $e(x)=e^{2\pi i x}$, and $N=234446$. Its Fricke eigenvalue is $-1$, giving root number $+1$. Put $\alpha_0=2\pi/\sqrt N$ and $J_m=\int_1^\infty e^{-\alpha_0 mt}(\log t)^2\,dt$. The folded completed Mellin transform gives $\Lambda''(1)=2\sum_{m\ge1}a_m J_m$.

For $q=p^n$, with $p$ an odd prime outside $N$, put $\lambda(a/q)=2\pi\int_0^\infty f(a/q+iy)\,dy$. Define the smooth even weight
$$
K_N(x)=4\sum_{m\ge1}mJ_m\cos(2\pi m x).
$$
Its Fourier coefficients decay exponentially and its first cosine coefficient is positive. The exact identity is
$$
\Lambda''(1)=\lim_{n\to\infty}\frac1{\varphi(p^n)}
\sum_{a\in(\mathbb Z/p^n)^\times}
K_N(a/p^n)\operatorname{Re}\lambda(a/p^n).
$$
This is a complex comparison with the raw plus modular symbols used in Mazur–Tate elements. Multiplying each symbol by the curve's fixed period normalization just multiplies the limit by the same scalar.

## Additive Fourier coefficients

Choose integers $A,c$ with $Aq-aNc=1$, so $c\equiv-(aN)^{-1}\pmod q$. The matrix with rows $(A,a),(Nc,q)$ is in $\Gamma_0(N)$. Composing with Fricke gives the matrix with rows $(aN,-A),(qN,-Nc)$. It maps $c/q+it$ to $a/q+i/(Nq^2t)$. Its weight-two transformation for $f$, using Fricke eigenvalue $-1$, multiplies $f(c/q+it)$ by $Nq^2t^2$. For any splitting height $y_0>0$, the transformed Jacobian cancels this factor. Therefore with $y_1=1/(Nq^2 y_0)$,
$$
\lambda(a/q)=\sum_{m\ge1}\frac{a_m}{m}
\big(e(am/q)e^{-2\pi m y_0}+e(cm/q)e^{-2\pi m y_1}\big).
$$
The matrix identity is checked in Lean. Set $y_0=q^{-3/2}$ and $y_1=q^{-1/2}/N$ so the dual sum is shorter.

For $0<|r|\le q/(2p)$ let $B_q(r)$ be the average of $\lambda(a/q)e(-ra/q)$ over units modulo $q$. The first sum uses the normalized Ramanujan sum. It is zero unless $m\equiv r\pmod{q/p}$, is bounded in absolute value by 1, and equals 1 for $m=r>0$. All other contributing $m$ can be written $m=r+jq/p$ with $j\ge1$, and $m\ge jq/(2p)$. Hasse's bound on local roots and the Euler recurrences give $|a_m|\le d(m)\sqrt m$, so $|a_m/m|\ll m^{-3/8}$ by $d(m)\ll m^{1/8}$. Using the integral bound for a decreasing function gives $\sum_{j\ge1}j^{-3/8}e^{-h j}\ll h^{-5/8}$ for $h>0$. The direct off-diagonal error is therefore $O(q^{-3/8}q^{5/16})=O(q^{-1/16})$.

The second sum uses the Kloosterman sum with frequencies $-r,-mN^{-1}$. For $q=p^n$ it has absolute value at most $2\sqrt{pq\gcd(r,m,q)}$. To see this, first divide both frequencies by their common $p$-power and reduce the modulus, giving the same factor for the omitted lifts. At least one new frequency is a unit. Write a unit residue as $x+p^{\lceil n/2\rceil}y$ and expand its inverse to first order modulo $p^n$. Summing over $y$ forces $A x^2\equiv B\pmod{p^{\lfloor n/2\rfloor}}$ for the two new frequencies $A,B$. For $n\ge2$, either there are no roots or both frequencies are units and there are at most two roots modulo $p^{\lfloor n/2\rfloor}$, by odd-prime Hensel lifting. Each root gives at most $p$ lifts to the range of $x$ if $n$ is odd and one if $n$ is even. This proves the bound, with $n=1$ covered by the trivial bound. Thus the normalized dual error is $O(\sqrt{|r|}\,q^{-1/2}q^{5/16})=O(\sqrt{|r|}\,q^{-3/16})$. In total,
$$
B_q(r)=\mathbf1_{r>0}\frac{a_r}{r}e^{-2\pi r q^{-3/2}}+
O\big(q^{-1/16}+\sqrt{|r|}\,q^{-3/16}\big)
$$
uniformly for the specified $r$, with constants depending on $f,p$. The main term is understood to be absent for negative $r$.

The plus-symbol average against $\cos(2\pi r a/q)$ is the real part of $(B_q(r)+B_q(-r))/2$. For $r>q/(2p)$ one can use the polynomial bound $\max_a|\lambda(a/q)|=O(q^{5/8})$ from splitting at $1/(q\sqrt N)$. Since $mJ_m\ll e^{-\alpha_0m/2}/m^2$, the high-frequency part is negligible and the errors for the remaining frequencies sum to $o(1)$. The Fourier limits give the displayed identity for $\Lambda''(1)$.

## Ordinary stabilization at 13

For the target curve the exact count gives $a_{13}=-6$, so the roots of $X^2-a_{13}X+13$ are $-3\pm2i$. Let $\beta$ denote the ordinary root, with $\beta\equiv7\pmod{13}$ in the chosen $13$-adic embedding of $\mathbb Q(i)$. Its complex modulus is $\sqrt{13}$. In the wild tower, an unnormalized ordinary stabilized packet has the shape $\Theta_n-\beta^{-1}\nu_{n-1,n}\Theta_{n-1}$, where $\nu$ is the lift sum on unit residues. The usual weight-two Hecke relation on the primitive gives $\pi\Theta_{n+1}=a_p\Theta_n-\nu_{n-1,n}\Theta_{n-1}$. Since $\pi\nu_{n,n+1}\Theta_n=p\Theta_n$ and $a_p-p/\beta=\beta$, the stabilized numerator reduces to $\beta$ times the previous stabilized numerator. For a 1-periodic test $K$, pairing the transfer with $K(a/p^n)$ and dividing by $\varphi(p^n)$ is exactly the previous level normalized pairing with
$$
(T_pK)(x)=p^{-1}\sum_{j=0}^{p-1}K((x+j)/p).
$$
The operator preserves the constant term and relabels the Fourier coefficient of frequency $p r$ as frequency $r$. The inverse test
$$
K_{\beta,N}=\sum_{j\ge0}\beta^{-j}T_{13}^{j}K_N
$$
converges uniformly and still has exponentially decaying Fourier coefficients. Since $(1-\beta^{-1}T_{13})K_{\beta,N}=K_N$, the very same completed derivative is the corresponding complex limit of normalized pairings with the unnormalized stabilized packets. Here the symbols in $\Theta_n$ are taken before the fixed period normalization, or the limit is multiplied by that period. This formula makes the extra real limit required from ordinary augmentation precise.

## Why fourth augmentation alone does not force this limit

Write $[a]$ for a group-ring basis element and $I_n$ for the augmentation ideal of the integral group ring of units modulo $13^n$. Any packet $([14]-1)^4[a_n]$ lies in $I_n^4$. These packets are compatible under reduction whenever $a_n$ is. Their absolute coefficient sum is bounded by 16.

For a continuous nonconstant 1-periodic $K$, write $\Delta K(x)=K(14x)-K(x)$. The fourth difference cannot vanish identically. A continuous function fixed by dilation by 14 is constant by evaluating it at $x/14^n$, and each positive difference vanishes at 0. Applying this to successive differences proves the claim. Choose $x=A/(13^d-1)$ in $(0,1)$ where $\Delta^4 K(x)\ne0$, using continuity and density. Along $n=dk$, choose $a_{dk}=A(1+13^d+\cdots+13^{d(k-1)})+c$, where $c\equiv1-A\pmod{13}$. The residues lie in the principal units and are compatible, hence determine residues at the intervening levels. The ratios $a_{dk}/13^{dk}$ tend to $x$. Pairing the integral packet with $a\mapsto K(a/13^{dk})$ gives $\Delta^4 K(a_{dk}/13^{dk})$ exactly and tends to a nonzero value. For an even $K$, the sum of this packet and its image under $a\mapsto -a$ gives an even packet with twice that pairing. The argument also applies to the real or imaginary component of a nonconstant complex weight.

The bounded packets have normalized pairings tending to zero because the group size grows. The construction below treats the normalized limit and the ordinary scaled reduction relation.

## A compatible integral example with a nonzero normalized limit

This stronger construction matches the scaled compatibility relation and the normalization that occur at the ordinary root. Use $p=13$, $g=14$, and the same $\beta$. Let $c_m=2mJ_m$ for $m>0$, the complex Fourier coefficients of the even kernel $K_N$. The substitution $t=1+v/m$ shows
$$
mJ_m=e^{-\alpha_0m}\int_0^\infty e^{-\alpha_0v}\log^2(1+v/m)\,dv,
$$
so $0<c_m\le c_1$. Set $s=\beta/p$, so $|s|=p^{-1/2}<1$. The continuous even function
$$
F(x)=\sum_{k\ge0}s^k\cos(2\pi p^k x)
$$
satisfies $T_pF=sF$. Let $H=\Delta^4K_{\beta,N}$. Since $p^k$ is never a multiple of $g$, the coefficient of $H$ at either frequency $\pm p^k$ is the coefficient of $K_{\beta,N}$ there. Hence
$$
\int_0^1 F(x)H(x)\,dx
=\sum_{k,j\ge0}s^k\beta^{-j}c_{p^{k+j}}.
$$
The $k=j=0$ term is $c_1$ and the sum of the absolute values of all remaining terms is bounded by $c_1((1-1/\sqrt{13})^{-2}-1)<c_1$. Thus the integral is nonzero.

There exist Gaussian integer group-ring elements $\nu_n$ on the units modulo $p^n$ whose coefficients are uniformly bounded, satisfy $\pi\nu_n=\beta\nu_{n-1}$ for $n\ge2$, and have normalized pairings converging to $\int_0^1 F(x)H(x)\,dx$. Here $\pi$ is reduction. To prove existence, round $F$ at the finitely many nodes of level one. Inductively, for each unit parent $a$ let $e_{n-1}(a)$ be the difference between its previously rounded coefficient and the target $F(a/p^{n-1})$. Assign the $p$ children $b$ the preliminary complex values
$$
u_b=F(b/p^n)+s e_{n-1}(a).
$$
Their sum is exactly $\beta$ times the parent coefficient, a Gaussian integer. Round the real and imaginary parts separately to integers preserving their respective total and the expectation of each child value. For real inputs, take the floors and write the fractional parts in order as $r_j$. Their total is integral. For a common independent uniform $U\in[0,1)$ in this parent block, add $\lfloor U+\sum_{i\le j}r_i\rfloor-\lfloor U+\sum_{i<j}r_i\rfloor$ to the floor at position $j$. These increments are 0 or 1, sum to the total fractional part, and have expectations $r_j$. Use independent uniforms for distinct parent blocks and coordinates.

The resulting coefficient errors obey $e_n(b)=s e_{n-1}(\pi b)+w_{n,b}$, where each new rounding error $w$ has conditional mean zero and modulus at most $\sqrt2$. This gives a uniform pointwise bound on all $e_n$. For a fixed continuous test $V$, let $E_n(V)$ be the normalized pairing with the errors and $W_n(V)$ its pairing with the fresh errors. Conditional independence across parents gives $\mathbb E|W_n(V)|^2\le2\|V\|_\infty^2/\varphi(p^{n-1})$. Chebyshev's inequality and Borel–Cantelli give $W_n(V)\to0$ almost surely, simultaneously for the countably many tests $V=T_p^jH$. The exact recursion is $E_n(V)=s E_{n-1}(T_pV)+W_n(V)$. Iterating a fixed number of times and then letting that number increase proves $E_n(H)\to0$ since $|s|<1$, $T_p$ is a sup-norm contraction, and the errors are uniformly bounded. The unit-residue Riemann sums of $FH$ converge to its ordinary integral. This proves the existence claim.

Now set $\mu_n=([g]-1)^4\nu_n$. It lies in $I_n^4$ over $\mathbb Z[i]$, has uniformly bounded coefficients and satisfies $\pi\mu_n=\beta\mu_{n-1}$. Its normalized pairing with $K_{\beta,N}$ tends to the nonzero integral above. Adding the translate by $[-1]$ makes it even and doubles the limit. At the ordinary $13$-adic embedding, $\beta^{-n}\mu_n$ is an exactly compatible integral system. Fourth augmentation, scaled compatibility, bounded coefficients, evenness, and existence of the normalized complex limit therefore permit a nonzero limit even for the actual test kernel. To prove vanishing on the curve's genuine packets requires a further identity or estimate particular to its modular symbols.

## Integral examples satisfying the raw Hecke recurrence

The same construction can impose the actual second-order Hecke norm relation at 13 on a real integral tower before stabilization. Let $s=\beta/13$ and $\bar s=\bar\beta/13$. Put $b_{-1}=0$, $b_k=\sum_{j=0}^k s^j\bar s^{k-j}$ for $k\ge0$, and
$$
F_{\mathrm{raw}}(x)=\sum_{k\ge0} b_k\cos(2\pi13^k x).
$$
The coefficients are real, $b_0=1$, and $13b_{k+1}=-6b_k-b_{k-1}$. Since $|b_k|\le(k+1)13^{-k/2}$, the series is uniformly convergent and satisfies
$$
13T_{13}F_{\mathrm{raw}}(x)=-6F_{\mathrm{raw}}(x)-F_{\mathrm{raw}}(13x).
$$
At level $n$, for each block of 13 children of a unit $a$ at level $n-1$, adjust every child's value by $(-6e_{n-1}(a)-e_{n-2}(\pi a))/13$, where $e$ denotes earlier rounding error. The adjusted sum is the integer $-6\nu_{n-1}(a)-\nu_{n-2}(\pi a)$, so the same unbiased rounding applies. Finite start-up choices for levels one and two are arbitrary, and from level three the integer packets satisfy $\pi\nu_n=-6\nu_{n-1}-\operatorname{Tr}_{n-2,n-1}\nu_{n-2}$, with $\operatorname{Tr}$ denoting the sum over lifts. The pointwise error bound follows from $(6+1)/13<1$. The recursion for normalized error pairings is
$$
E_n(V)=-\tfrac6{13}E_{n-1}(T_{13}V)-\tfrac1{13}E_{n-2}(T_{13}^2V)+W_n(V).
$$
The same conditional variance estimate makes $W_n(T_{13}^jV)\to0$ for all fixed $j$ almost surely. Expanding the recursion to a fixed depth and then increasing the depth proves $E_n(V)\to0$ because the sum of absolute coefficients at each expansion is $7/13$. Thus the normalized pairings converge to the integrals against $F_{\mathrm{raw}}$.

Apply $([14]-1)^4$ to the real integral tower and add its translate by $[-1]$. Reduction and transfer are equivariant under these translations, so the raw Hecke recurrence remains exact. The coefficients are still bounded, and the even packet lies in $I_n^4$ at every level. Its $K_N$ pairing tends to twice $\int_0^1F_{\mathrm{raw}}(x)\Delta_{14}^4K_N(x)\,dx= \sum_{k\ge0}2b_k c_{13^k}$. Again the main term dominates since the sum of the relative bounds for $k\ge1$ is $(1-1/\sqrt{13})^{-2}-1<1$. Stabilization gives the very same nonzero pairing with $K_{\beta,N}$ by transfer duality. Consequently even the exact raw Hecke relation at 13, the rational integral lattice, augmentation, and a convergent normalized pairing together still admit a nonzero limit for this kernel.
