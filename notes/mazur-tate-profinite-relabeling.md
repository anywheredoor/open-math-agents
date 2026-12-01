# Norm relations across all primes and the complex central derivative

Let $E=234446.a1$, $N=234446$, and let $f=\sum_{m\ge1}a_m e(mz)$ be its weight-two newform, with $e(x)=e^{2\pi i x}$. Use $\lambda(x)=2\pi\int_0^\infty f(x+iy)\,dy$ at rational cusps. Put $\alpha=2\pi/\sqrt N$, $J_j=\int_1^\infty e^{-\alpha jt}\log^2(t)\,dt$, and $K(x)=4\sum_{j\ge1}jJ_j\cos(2\pi j x)$. Thus $K$ is the even smooth kernel of the normalized modular-symbol limit in [the preceding note](mazur-tate-additive-limit.md). Write $c_j=2jJ_j$ for its Fourier coefficient at either frequency $\pm j$.

## Complex limits under a $p$-adic relabeling

Fix an odd prime $p\nmid N$ and a unit $u\in\mathbb Z_p^\times$, with $u_n$ its residue modulo $q=p^n$. Put
$$
A_{p,n}(u)=\frac1{\varphi(q)}\sum_{a\in(\mathbb Z/q)^\times}
\operatorname{Re}\lambda(a/q)\,K(u_n a/q).
$$
Then the pointwise limit is
$$
A_p(u)=\sum_{\substack{j\ge1\\ ju\in\mathbb Z\setminus\{0\}}}
c_j\,\frac{a_{|ju|}}{|ju|}.
$$
In particular, the limit is zero at every nonrational $p$-adic unit. For reduced $u=b/d\in\mathbb Q^\times\cap\mathbb Z_p^\times$ with $d>0$, the formula reads
$$
A_p(b/d)=\frac{2d}{|b|}\sum_{k\ge1}a_{|b|k}J_{dk}.
$$
It is independent of the auxiliary prime wherever the same rational relabeling is a unit. At $u=1$ it gives $\Lambda''(1)$.

To prove the pointwise formula, write $D_q(k)$ for the normalized additive average of $\lambda(a/q)e(-ka/q)$ over unit residues. Use the asymmetric cusp split from the preceding note, with direct and dual heights $q^{-3/2}$ and $q^{-1/2}/N$. The dual Kloosterman estimate is $O(\sqrt{\gcd(k,q)}q^{-3/16})$ for all $k$. In the direct sum only $m\equiv k\pmod{q/p}$ can occur. Denote its smallest positive solution by $b_q(k)\in[1,q/p]$. The terms above $b_q(k)$ are $O(q^{-1/16})$ uniformly, by $|a_m/m|\ll m^{-3/8}$ and the range $m=b_q(k)+j q/p$, $j\ge1$. The first term is bounded by $O(b_q(k)^{-3/8})$, and its Ramanujan coefficient is 1 if $b_q(k)\equiv k\pmod q$.

For each fixed $r\ge1$, use $k=\pm r u_n$. Here $\gcd(k,q)=\gcd(r,q)\le r$. If $\pm r u$ is a positive integer, the smallest positive solution eventually equals that integer, with Ramanujan coefficient 1. In every other case $b_q(k)\to\infty$: any bounded positive subsequence would give a fixed integer congruent to $\pm r u$ modulo arbitrarily large powers of $p$, hence equal to it. The cosine average therefore tends to $a_{|ru|}/(2|ru|)$ when $ru$ is an integer and to zero otherwise. The bounds also give a dominating bound $O(1+\sqrt r)$ uniform in $q,u$, so the exponential decay of $c_r$ justifies the sum over frequencies.

For each $\epsilon>0$, at most finitely many units $u$ satisfy $|A_p(u)|\ge\epsilon$. Indeed, discard a uniformly small Fourier tail and then use $|a_m/m|\ll m^{-3/8}$ to discard large output frequencies for each of the remaining finitely many $r$. The remaining values come from finitely many rationals $\pm m/r$. It follows that $A_p$ tends to zero as $u$ approaches any point through distinct units. Thus $\Lambda''(1)=0$ if and only if the pointwise limiting function $A_p$ is continuous at 1. The topology statement from finite superlevel sets is checked in Lean.

The order of the limits matters. For a fixed $k\ge1$ and $n>k$, put $u^{(n)}=1+p^{n-k}$. The same Ramanujan calculation gives the diagonal limit
$$
\lim_{n\to\infty}A_{p,n}(u^{(n)})=
\sum_{p^k\mid r} c_r\frac{a_r}{r}
-\frac1{p-1}\sum_{v_p(r)=k-1}c_r\frac{a_r}{r}.
$$
In the bounded output frequencies the Ramanujan factor is 1 for $v_p(r)\ge k$, $-1/(p-1)$ for $v_p(r)=k-1$, and 0 otherwise. For all other output frequencies the earlier uniform bounds apply. At $p=101$ the exact coefficient is $a_{101}=0$ and the Hecke recurrence gives $a_{p^2 m}=-p a_m$, $a_{p^4m}=p^2a_m$ for every $m$. The diagonal limits at $k=2$ and $k=4$ then have opposite signs, since the relevant $J$-weighted sums of $a_m$ at heights at least $p^2$ are positive by the sign of $f(it/\sqrt N)$ there. Thus the finite-level functions fail to be equicontinuous at 1 regardless of the value of $\Lambda''(1)$.

## A balanced multiplier preserving all finite norm relations

Take the profinite unit $\sigma\in\widehat{\mathbb Z}^\times$ whose $101$-adic component is 1 and whose other local components are the rational integer 101. Let $\sigma_M$ be its unit residue modulo $M$ and let $[\sigma_M]$ be the basis element in the group ring of $(\mathbb Z/M)^\times$. Set
$$
D_M=([\sigma_M]+[\sigma_M]^{-1}-2)^2
=[\sigma_M]^{-2}([\sigma_M]-1)^4.
$$
For the genuine even modular-symbol packet $\Theta_M$ of $E$, define the altered packet $\Xi_M=D_M\Theta_M$. It is in the fourth augmentation power after the same fixed scaling that makes $\Theta_M$ integral. Such a common denominator is available from Appendix A of Bullach and Honnor because $N$ is squarefree. The group-ring multiplier is carried to its lower-level version by restriction. Transfer is coefficient pullback, so it intertwines multiplication by a group element upstairs with multiplication by that group's image downstairs. It therefore intertwines $D_M$ as well. The two norm relations, at primes respectively inside and outside $M$, follow for $\Xi_M$ from the exact relations for $\Theta_M$. This holds for all $M$ and all primes including the bad primes, with the original Euler terms. $D_M$ is fixed under inversion, so the finite functional equations are also preserved. The packet stays even because all multiplication is in the abelian group ring. [Mazur–Tate norm relations and integrality](https://dominikbullach.github.io/MazurTate.pdf)

To examine the altered normalized complex limit, use the unnormalized real symbols (equivalently, undo the fixed period and denominator scalings). At the prime 101 the altered tower is identically zero. For every other odd good prime, its limiting pairing against $K$ is
$$
A_p(101^2)+A_p(101^{-2})-4A_p(101)-4A_p(101^{-1})+6A_p(1).
$$
Put $g=101$, $A=\Lambda''(1)$, and $B_i=2g^i\sum_{m\ge1}a_m J_{g^i m}$ for $i=1,2$. The $a_g=0$ Hecke recurrence and the rational-relabeling formula give $A_p(g)=-B_1/g$, $A_p(g^2)=-A/g$, and $A_p(g^{-i})=B_i$. Therefore the altered complex limit at these primes is the same strictly negative number
$$
(6-1/101)A+B_2-4(1-1/101)B_1 .
$$
Here $|A|<10^{-28}$ by the independent enclosure. Writing $F(t)=f(it/\sqrt N)$ gives $B_i=2g^i\int_1^\infty F(g^i t)\log^2(t)\,dt$. The earlier sign certificate gives $F(t)>0$ for $t\ge70$. On $5\le t\le6$, use $F(101t)>\frac12 e^{-\alpha 101t}>1/(2\cdot 100000)$ and $\log^2(t)>1$, since $1/80<\alpha<1/70$, $101t\le606$, and $e^9<100000$. Thus $B_1>101/100000$. For $B_2$ one may use $|F(101^2 t)|\le3e^{-100t}$ for $t\ge1$, since $\alpha101^2>100$ and $\sum_{m\ge1}m^2 q^m\le3q$ for $q\le1/4$. Then $|B_2|\le12\cdot101^2(101/10000)e^{-100}<10^{-30}$ using $\log^2(t)\le2t$ and $e^{5/2}>10$. Lean checks the exact linear combination and the strict negative inequality with these bounds.

The altered packets thus satisfy every finite Hecke norm relation and finite functional equation and lie in the fourth augmentation power, while giving different complex limits at different auxiliary primes. An argument proving the genuine complex vanishing must use additional information, such as the additive rational-cusp structure relating these prime towers. The limit profile above specifies exactly what continuity at the identity would need to establish.

The multiplier $1+D_M$ gives a related test when fourth augmentation is already assumed for the genuine packets at the levels in question. It preserves augmentation membership and all the same norm and finite functional equations. For every finite character $\chi$, $\chi(1+D_M)=1+(2\operatorname{Re}\chi(\sigma_M)-2)^2>0$, so no primitive-character vanishing status changes. On the trivial cyclotomic branch it also has constant term 1, preserving the leading augmentation class. Its complex limits are $A$ at 101 and $A+(6-1/101)A+B_2-4(1-1/101)B_1$ at the other odd good primes. Taking the component of $\sigma$ to be 1 at any additional finite set of primes leaves all packets supported on that set unchanged.
