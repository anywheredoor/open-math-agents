# Supersingular cyclotomic layers of the rank-four curve at 57715

Let $E$ be $y^2=x^3-57715^2x$ and let $K_n$ be layer $n$ of the cyclotomic $\mathbf Z_3$-extension of $\mathbf Q$. The curve has Mordell–Weil rank four, good supersingular reduction at 3 with $a_3=0$, and complex analytic order two or four. Write $\Lambda=\mathbf Z_3[[T]]$ with $1+T$ corresponding to 4 on the wild cyclotomic group. Put

\[
 P_j=\Phi_{3^j}(1+T),\quad
 a_n=\prod_{\substack{1\le j\le n\\ j\text{ odd}}}P_j,\quad
 b_n=\prod_{\substack{1\le j\le n\\ j\text{ even}}}P_j,\quad
 \omega_n=T a_n b_n .
\]

The calculation gives $\operatorname{rank}E(K_n)=4$ and
\[
 \Sha(E/K_n)[3^\infty]^\vee\simeq\Lambda/(a_n,b_n)
\]
for every $n$. Every nontrivial wild cyclotomic complex twist at 3 has nonzero central value. Thus every layer has the same complex analytic order as the base. [Rational rank and central value](congruent-rank-four-57715.md)

## Signed series and complex twist values

Compile `congruent_cyclotomic_jet.c` and run it with `57715 3 n` to sum the Gaussian modular symbols of the reduced cusps at conductor $3^{n+1}$. The optional `raw-depth` argument uses the quotient by the tame subgroup before stabilization. Write $\Theta_n$ for this element in the usual period normalization. The raw calculation uses the common period factor from the Gaussian primitive. Passing to the total real Néron period multiplies all raw elements by the same 3-adic unit. [Period convention and the ordinary calculation](congruent-height-pencil-57715.md#the-cyclotomic-and-anticyclotomic-height-matrices)

For a faithful character of $\operatorname{Gal}(K_n/\mathbf Q)$, Birch–Stevens identifies $\Theta_n(\chi)$ with $\tau(\chi)L(E,\chi^{-1},1)/\Omega_E$, after the matching choice of inverse in the group ring. Use the Coleman signs of Kim–Kurihara §3.1.4, in which the interpolation signs are $(-1)^{(n+1)/2}$ for odd $n$ and $(-1)^{n/2+1}$ for even $n$. The exact character relations give
\[
 \Theta_n\equiv\begin{cases}
 (-1)^{(n+1)/2}b_n L^+ & n\text{ odd},\\
 (-1)^{n/2+1}a_n L^- & n\text{ even}
 \end{cases}\pmod{\omega_n}.
\]
For the imprimitive characters one can descend two layers at a time: the projected Mazur–Tate element is the transfer of $-\Theta_{n-2}$ because $a_3=0$. At a character of order at most $3^{n-2}$ the transfer evaluates as multiplication by 3, while a character of order $3^{n-1}$ gives zero. This extends the primitive interpolation identity to every character since adjoining two layers adds a factor $P_{n-1}$ to the parity product and changes the sign. At the trivial character the central value vanishes. [Kim–Kurihara, §§1.3 and 3.1.4](https://kurihara.math.keio.ac.jp/RefinedConjectures(KimKuirhara).pdf#page=16)

Reduction of the raw polynomials modulo 3 gives first nonzero terms $2T^6$ at $n=2$ and $T^{10}$ at $n=3$. Here $a_2\equiv T^2$, $b_3\equiv T^6$, and both interpolation signs are positive. The signed reductions therefore have first nonzero terms of degree four, with leading ratio $L^+:L^-=1:2$ after ignoring the common unit. The layer-four raw polynomial independently starts at $T^{24}$ modulo 3. Lean checks the layer-two and layer-three integer bucket reductions and the nonzero difference of the two leading residues. [Exact bucket generator](../congruent_cyclotomic_jet.c) · [Lean arithmetic receipt](../CongruentSupersingular57715.lean)

The four rational Mordell–Weil directions inject into each signed Selmer group over $K_\infty$ by Kummer and restriction. They satisfy both signed norm conditions, and there is no global 3-torsion in this pro-3 extension. By the Pollack–Rubin signed main conjecture, the rational directions give a lower bound of four on $\operatorname{ord}_T L^\pm$. The reductions then prove $L^\pm=T^4 V^\pm$ with $V^\pm\in\Lambda^\times$. In particular, if $\chi$ has order $3^n$, $n\ge1$, then
\[
 v_3(\Theta_n(\chi))=\frac{4+q_n}{\varphi(3^n)},\qquad
 q_n=\sum_{\substack{1\le j<n\\j\not\equiv n\ (2)}}\varphi(3^j).
\]
Indeed, $T$ evaluates to a uniformizer and for $j<n$ the factor $P_j$ has valuation $\varphi(3^j)/\varphi(3^n)$. This implies nonvanishing of every indicated complex twist. Artin factorization shows that the analytic order of each $L(E/K_n,s)$ is the same as the analytic order over $\mathbf Q$. [Pollack–Rubin main conjecture for CM curves](https://annals.math.princeton.edu/2004/159-1/p11)

## Fine Selmer control and the global image

Use $M=T_3E$, $W=E[3^\infty]$, and $S=\{2,3,5,7,17,97,\infty\}$. There is no local $W$ at the places over $S$. At 3 the reduction group has order four and the supersingular height-two formal group has no 3-torsion over $\mathbf Q_3$. At each odd bad prime the type is $I_0^*$ with geometric component group of order four. At 2 the minimal discriminant has valuation six and the conductor has exponent five, so the additive fiber has two geometric components by Ogg's formula and has no 3-primary component group. The additive connected reduction groups contribute no 3-torsion. Both global and local nonexistence of 3-torsion persists over the pro-3 extensions by the nonzero-invariants property for finite 3-groups acting in characteristic 3. At the finite bad primes other than 3, local Euler characteristic and duality give $H^1(K_{n,v},E[3])=0$, hence $H^1(K_{n,v},W)=H^1(K_{n,v},M)=0$. Local $H^2(K_{n,v},M)$ vanishes at every place in $S$ by duality, with positive-degree real cohomology zero at 3.

Write $X^\pm_\infty$ for the signed duals and $X^0_n$ for the fine Selmer dual over $K_n$. Kim's no-finite-submodule theorem applies to both $X^\pm_\infty$. With characteristic ideal $(T^4)$ each is free of rank four over $\mathbf Z_3$. Its surjection onto the dual of the injected rational Kummer subgroup is therefore an isomorphism, giving $X^\pm_\infty\simeq(\Lambda/T)^4$. The base usual Selmer group injects into both signed infinite groups because at the base both signed norm subgroups are the full local group. Consequently the base usual Selmer group is the rational Kummer subgroup and $\Sha(E/\mathbf Q)[3^\infty]=0$. [Kim's signed no-finite-submodule theorem](https://homepages.ecs.vuw.ac.nz/~bdkim/Nontrivial2.pdf#page=2)

For $P=(-56644,2633946)$ the formal parameter $t$ of $[4]P$ satisfies $t/3\equiv7\pmod9$ by exact rational arithmetic. The formal logarithm is congruent to $t$ modulo 9 and identifies $E_1(\mathbf Q_3)$ with $3\mathbf Z_3$. Hence the global rational lattice maps primitively onto the free local rank-one lattice, and its divisible Kummer subgroup surjects onto the local one with kernel of corank three. Thus $X^0_0\simeq\mathbf Z_3^3$. Fine Selmer restriction is an isomorphism onto invariants, by inflation–restriction on the global and $S$-local cohomology using vanishing of the corresponding $H^0(W)$. The infinite fine dual is a quotient of either signed dual and is annihilated by $T$. We obtain $X^0_\infty\simeq X^0_n\simeq(\Lambda/T)^3$ for every $n$. Via Poitou–Tate, the vanishing of the local $H^2(M)$ identifies $H^2(G_{K_n,S},M)$ with $X^0_n$ and $H^2_{\mathrm{Iw}}$ with $X^0_\infty$. [Exact point arithmetic](../congruent_heights_57715.py)

The global Iwasawa $H^1$ is free of rank one. One can use Kato's global freeness theorem since the residual representation is already irreducible at 3. There is also a direct check: a minimal perfect model of global Iwasawa cohomology has degrees 1 and 2 by residual cohomological dimension and $H^0=0$. Base $H^2$ has rank three and base $H^1$ rank four by the global Euler characteristic, so the two terms have ranks four and three. The image of the differential is exactly $T\Lambda^3$ by its cokernel $(\Lambda/T)^3$. Dividing the differential by $T$ splits off a free rank-one kernel. [Kato, Theorem 12.4](https://www.numdam.org/article/AST_2004__295__117_0.pdf)

Derived specialization gives the exact sequence
\[
 0\longrightarrow H^1_{\mathrm{Iw}}/\omega_n\longrightarrow H^1(G_{K_n,S},M)
 \longrightarrow H^2_{\mathrm{Iw}}[\omega_n]\longrightarrow0.
\]
Restriction from layer zero to layer $n$ induces the identity on the right-hand terms. To see this, write restriction as the norm inclusion $\Lambda/T\to\Lambda/\omega_n$. Its lift to the two-term resolutions is multiplication by $\omega_n/T$ in degree zero and the identity in degree one. Here $T H^2_{\mathrm{Iw}}=0$. At the base, all of global compact $H^1$ lies in the compact Selmer group since both have rank four and the local quotient by the Kummer lattice is torsion-free. These restricted base classes contribute zero to the local quotient by Kummer at layer $n$. Hence the finite-layer global image in that quotient is exactly the image of $H^1_{\mathrm{Iw}}/\omega_n$.

## Integral presentation and Smith exponents

Take a global Iwasawa generator $w$. The signed Poitou–Tate sequence identifies the cokernels of $\mathrm{Col}^\pm(\operatorname{loc} w)$ on $\Lambda$ with the kernels of $X^\pm_\infty\to X^0_\infty$. Each kernel is free of rank one over $\mathbf Z_3$ with trivial $T$-action, so write $\mathrm{Col}^\pm(\operatorname{loc}w)=T u_\pm$ with $u_\pm$ units. Reciprocity applied to the same rational Kato class in both Coleman maps gives $u_+/u_-=V^+/V^-$. Both maps use the same period and the same local Euler factors, and the bad primes are additive. In particular $k=u_+-u_-$ is a unit by the two signed residues. [Kato reciprocity and the signed maps](https://kurihara.math.keio.ac.jp/RefinedConjectures(KimKuirhara).pdf#page=16)

In the joint Coleman basis $e_1=(1,1)$, $e_2=(T,0)$, the ordinary local Kummer quotient has relations $a_n e_2$ and $T b_n e_1-b_n e_2$. These are the local relations of Kim–Kurihara Proposition 5.5 and §5.3.2, using $a_3=0$ and $(3-1)/2=1$. The additional global relation is $T u_-e_1+k e_2$. Eliminate $e_2$ using the unit $k$. The two local relations give $T a_n e_1$ and $T b_n e_1$ up to units, since $u_-$ and $u_+$ are units. Thus the kernel of the map from the usual dual to the fine dual is $\Lambda/(Ta_n,Tb_n)$. Augmentation splits off a copy of $\mathbf Z_3$ with torsion kernel $\Lambda/(a_n,b_n)$, using multiplication by $T$. The fine dual is free over $\mathbf Z_3$, so this is all the torsion in the usual dual. Its free rank is four. To identify the torsion with $\Sha[3^\infty]^\vee$ one also needs to rule out any divisible $\Sha$ at layer $n$. The rank of $E(K_n)$ is at least four by restriction and at most four by the usual Selmer rank, which gives the identification. [Kim–Kurihara local presentation](https://kurihara.math.keio.ac.jp/RefinedConjectures(KimKuirhara).pdf#page=26)

For a concrete group structure, take $B$ to be the product of the earlier indices of parity opposite to $n$, so $\deg B=q_n$, and write the other product as $A'P_n$. Because $B$ divides $(1+T)^{3^{n-1}}-1$, we have $P_n\equiv3\pmod B$. The presentation on the free $\mathbf Z_3$-module $\Lambda/(B)$ is therefore multiplication by $3A'$. Multiplication by $A'$ is invertible over $\mathbf Q_3$, and its cokernel is the previous layer's group. The Smith exponents at layer $n$ are thus those at layer $n-1$ padded with zeros to length $q_n$, then increased by one. Equivalently,
\[
 \Sha(E/K_n)[3^\infty]\simeq
 \bigoplus_{j=2}^n(\mathbf Z/3^{n-j+1}\mathbf Z)^{q_j-q_{j-1}}.
\]
At $n=1,2,3,4$ the groups are respectively $0$, $(\mathbf Z/3)^2$, $(\mathbf Z/9)^2\oplus(\mathbf Z/3)^4$, and $(\mathbf Z/27)^2\oplus(\mathbf Z/9)^4\oplus(\mathbf Z/3)^{14}$. In particular the layer-to-layer increments of $v_3(\#\Sha[3^\infty])$ are $0,2,6,20,60,\ldots$.

## Comparison with the complex leading-term quotient

The complex leading-term ratio between layers $n$ and $n-1$ is the product of the primitive complex twist central values, with no derivative of the base curve in the ratio. The product of their Gauss sums, paired using $\tau(\chi)\tau(\chi^{-1})=3^{n+1}$, is the positive square root of the relative discriminant factor in the quotient by conductor–discriminant. The periods scale by the correct power of $\Omega_E$ because the extensions are totally real, the differential is minimal at the good prime 3, and elsewhere the extensions are unramified. Thus the discriminant-corrected period-normalized complex quotient has 3-adic valuation $4+q_n$.

Since the ranks are equal at every layer and there is no 3-torsion, the Mordell–Weil inclusion at adjacent layers has index prime to 3. For instance, restriction on the 3-primary Kummer modules induced by the inclusion is injective, precluding a 3-index. With absolute BSD height normalization by sums of local terms, the relative regulator therefore has valuation 4. The torsion and Tamagawa factors are 3-units. After removing these factors the relative complex quotient has valuation $q_n$, just as the exact arithmetic group does. This comparison holds for either possible base analytic order. The unresolved equality for this curve is still $L''(E,1)=0$.

## A complex reconstruction from the same rational cyclotomic tower

The ratios foregoing use products of primitive values. Their weighted averages instead recover the complex second derivative. Put $h=n+1$, $q=3^h$, and let $\mathbb E_q$ denote the average over primitive characters of order $3^n$ at conductor $q$. These are precisely the primitive even characters of conductor $q$. For positive $m$ prime to 3 write
\[
 C_q(m)=\mathbb E_q\,\chi(m)\,\frac{L(E,\chi^{-1},1)}{\Omega_E}.
\]
If $m\le q^{1/16}$ then, uniformly in $m$,
\[
 C_q(m)=\frac{a_m}{m\Omega_E}+O_{E,\epsilon}(q^{-1/4+\epsilon}).
\]
To obtain this estimate, split the twisted Mellin integral at reciprocal cutoff $X^{-1}$, where $X=\sqrt N q^{3/2}$ and the dual cutoff is $Y=\sqrt N q^{1/2}$. The direct sum has terms $a_\ell\chi^{-1}(\ell)\exp(-2\pi\ell/X)/\ell$. The dual sum has conjugate characters, cutoff $Y$, and root number $\chi^{-1}(N)\tau(\chi^{-1})^2/q$. For the direct sum, primitive character orthogonality is $\tfrac32$ times the indicator of $\ell\equiv\pm m\bmod q$ minus $\tfrac12$ times the indicator of $\ell\equiv\pm m\bmod q/3$. The diagonal is $\ell=m$. Every other term lies in a progression with modulus at least $q/3$ and first positive term greater than $q/4$ for all sufficiently large $q$. The coefficient bound $|a_\ell|\le\sqrt\ell\,d(\ell)$ and the exponential cutoff give total error $O_{E,\epsilon}(q^{-1/4+\epsilon})$.

For the dual sum, expand the two Gauss sums. The imprimitive characters have zero Gauss sum at modulus $q$, and full even-character orthogonality gives Kloosterman sums with product $\pm m\ell/N$. For unit $B$ write the corresponding sum as $S_q(B)=\sum_x e^{2\pi i(x+B/x)/q}$ over units $x$. Let $k=\lfloor h/2\rfloor$ and write $x=x_0+3^{h-k}t$, with $t$ modulo $3^k$. The sum over $t$ forces $x_0^2\equiv B\bmod3^k$. There are at most six lifts modulo $3^{h-k}$ and hence $|S_q(B)|\le6\cdot 3^k$. The average dual root-number factor for each term is thus $O(q^{-1/2})$. Summing coefficients to cutoff $Y$ gives the same $O_{E,\epsilon}(q^{-1/4+\epsilon})$ error as the direct sum. [Twisted functional equation and its Gauss factor](https://link.springer.com/article/10.1007/s40993-023-00499-x#Sec2)

Let $R=3^{\lfloor h/16\rfloor}$ and use a triangular cutoff:
\[
 F_q(s)=\sum_{\substack{m<R\\(m,3)=1}}(1-m/R)m^{1-s} C_q(m).
\]
The preceding estimate allows replacement of $C_q(m)$ by $a_m/(m\Omega_E)$, uniformly on a fixed small complex disk around 1. The triangular cutoff sum then converges locally uniformly to $G(s)/\Omega_E$, with $G(s)=(1+3^{1-2s})L(E,s)$. Indeed, the Mellin transform of $(1-x)_+$ is $1/(z(z+1))$. Shift its smoothing integral to a fixed small negative real part. The pole at zero gives $G(s)$, and the error tends to zero by the convexity bound at $\Re(s+z)>3/4$. Thus the complex derivatives $F_q^{(2)}(1)$ converge to $4L''(E,1)/(3\Omega_E)$.

The algebraic averages have an exact description at the 3-adic place. Write $\Theta_n=\sum_t c_t[4^t]$. For $\zeta_q$ primitive, Gauss inversion and primitive orthogonality give
\[
 q C_q(m)=\sum_t c_t\bigl(\zeta_q^{m4^t}+\zeta_q^{-m4^t}\bigr).
\]
In the orthogonality expansion, all terms constant on lifts from $q/3$ vanish against the sum of the three additive roots. The module generated over $\mathbf Z_3$ by the even unit-exponent pairs on the right is a saturated summand of $\mathbf Z_3[\zeta_q]$. In the cyclotomic polynomial presentation, the monomials split by exponents modulo 3 because $\Phi_q$ uses only multiples of 3. On the unit-exponent summand, projection to the even part is averaging with complex conjugation, possible since 2 is a unit. The relations in the even summand are the sums of three lifts of each pair of unit classes modulo $q/3$. Thus, as a module for $[4]$, this summand is isomorphic to $\Lambda/(P_n)$ via $[u]\mapsto\zeta_q^u+\zeta_q^{-u}$. In particular its reduction modulo 3 has lengths measured by $T$ in $\mathbf F_3[T]/T^{\varphi(3^n)}$.

Replace real logs in the $r$th derivative of $F_q$ at 1 by $\log_3$. After multiplying by $qR/3^r$, the result in this summand is the image of $\Theta_n W$, where
\[
 W=\sum_{\substack{m<R\\(m,3)=1}}(R-m)(-\log_3 m/3)^r[m].
\]
In the quotient at level $n-1$, distinct positive $m<R$ have distinct classes modulo $q/3$ up to sign. The weight at $m=1$ if $r=0$, or $m=2$ if $r>0$, is a unit for all sufficiently large $n$: $v_3(\log_3 2)=1$ since $4\equiv4\bmod9$. Thus the reduction of $W$ has $T$-order strictly less than $3^{n-1}$. On the other hand, $\Theta_n$ has reduction of $T$-order $q_n+4$ and, for $n\ge4$, $q_n+4+3^{n-1}<\varphi(3^n)$. Their product is consequently nonzero modulo 3 in $\Lambda/(P_n)$. The 3-adic valuation of its image lies in $[0,1)$ by saturation. The valuation of the 3-adic weighted derivative is therefore in $[r-h-v_3(R),r-h-v_3(R)+1)$ and tends to $-\infty$. This rules out a convergent 3-adic counterpart with these same finite averages and logarithm weights, even while their complex limit determines the desired derivative.
