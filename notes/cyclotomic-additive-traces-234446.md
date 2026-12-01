# Additive cyclotomic traces for 234446.a1

For $p=11$ and $p=13$, genuine modular symbols give algebraic integers at every wild cyclotomic layer whose fixed-frequency complex limits recover the coefficients needed for $\Lambda''(1)$. Their local valuations and the $p$-part of their norms are exact. The valuation of each additive trace is $5/p^n$ in degree $p^n$, and its cyclic lattice has index $p^4$ in the corresponding primitive cyclotomic lattice. This retains the fourth ordinary augmentation in the same sequence of algebraic integers used for the real limit. [Ordinary packet calculation](ordinary-packet-234446.md)

## Algebraic integers and their exact local valuations

Put $q=p^{n+1}$ for $n\ge1$, let $\zeta=\zeta_q$, and let $K_n=\mathbb Q(\zeta)^\Delta$, where $\Delta$ is the order-$(p-1)$ Teichmüller subgroup. Write $G_n=\operatorname{Gal}(K_n/\mathbb Q)=\langle\gamma\rangle$ with $\gamma$ induced by $1+p$, and set
\[
\eta_n=\operatorname{Tr}_{\mathbb Q(\zeta)/K_n}(\zeta)=\sum_{\delta\in\Delta}\zeta^{\delta}.
\]
Let $\theta(a)=2\operatorname{Re}\lambda(a/q)/\omega^+$ for the modular symbol $\lambda$ and the least positive real period $\omega^+$. The values $\theta(a)$ are integers because the cusp is equivalent to zero and the central value vanishes. Put $\Theta_n=\sum_{a\in(\mathbb Z/q)^\times}\theta(a)[a\bmod\Delta]$ and
\[
\mathcal A_n=\Theta_n\eta_n\in\mathcal O_{K_n}.
\]
The group ring acts by Galois automorphisms. The sum of the top $p$ conjugates of the primitive root $\zeta$ is zero because they are $\zeta$ times all $p$th roots of unity. Consequently $\operatorname{Tr}_{K_n/K_{n-1}}\eta_n=0$, and a transferred packet from $G_{n-1}$ acts as zero on $\eta_n$. Thus the ordinary stabilization changes $\mathcal A_n$ only by its ordinary unit-root scalar, and the raw expression above is an algebraic integer over $\mathbb Q$. [Integrality, unit roots and stabilization](ordinary-packet-234446.md) · [Bullach–Honnor, norm laws](https://dominikbullach.github.io/MazurTate.pdf)

Write $T=\gamma-1$, $b_{p,n}=[T^4](\Theta_n\bmod p)$ in $\mathbb F_p[T]/T^{p^n}$. The raw packets have zero coefficients below degree four in this quotient and
\[
b_{p,n}=\alpha_p^{n-1}b_{p,1}\quad\text{in }\mathbb F_p,
\qquad (\alpha_{11}, b_{11,1})=(5,2),\quad(\alpha_{13}, b_{13,1})=(7,11).
\]
Indeed the transfer factor modulo $p$ is $\Phi_{p^n}(1+T)=T^{p^{n-1}(p-1)}$, of degree at least ten. The fourth coefficient therefore equals the corresponding ordinary coefficient times the normalization by the $(n+1)$st power of the unit root, up to a fixed period factor. This proves the ratio formula from the ordinary series $T^4U(T)$ and the first-layer computation.

To compute the local valuation, work modulo $p$ in $\mathbb Z_p[\zeta]$. With $X=\zeta-1$ this is $\mathbb F_p[X]/X^e$ for $e=(p-1)p^n$, by the shifted Eisenstein cyclotomic polynomial. Put $\varpi_n=\eta_n-(p-1)$. In the tame trace of $(1+X)^a$, the coefficients in degrees $1$ through $p-2$ vanish modulo $p$. For such a degree $j$, the polynomial $\binom aj$ has no constant term and degree less than $p-1$, so it sums to zero over $\mathbb F_p^\times$. At degree $p-1$ its leading coefficient is $1/(p-1)!$ and the sum is one. Thus $\varpi_n\equiv X^{p-1}\pmod{X^p}$, so it is a uniformizer of the wild field. [Cyclotomic Eisenstein calculation](https://www.dpmms.cam.ac.uk/~jat58/all.pdf)

In this residue ring $\gamma X=X+X^p+X^{p+1}$. On a monomial of positive degree $j$, the difference $T$ raises the $X$-degree by at least $p-1$, with leading coefficient $j$ when $p\nmid j$ and the predicted degree is below $e$. Apply this four times beginning with $\varpi_n$. The degrees before the four steps are $p-1,2(p-1),3(p-1),4(p-1)$, nonzero modulo $p$. Since $5(p-1)<e$, the leading coefficient is $(-1)(-2)(-3)(-4)=24$. Any higher $T$-term raises the degree further. As $T$ kills constants, this gives
\[
\frac{\mathcal A_n}{\varpi_n^5}\equiv24b_{p,n}\pmod{\varpi_n},\qquad v_p(\mathcal A_n)=\frac5{p^n}.
\]
The two residue computations at the first layer give their first nonzero $X$-coefficient in degree $50$ or $60$, respectively, with value $4$ in both cases. Lean checks these by expanding the exact packets with Teichmüller representatives $a^p\bmod p^2$ for $1\le a\le p-1$. Splitting exponents into base-$p$ digits uses $(1+X)^p=1+X^p$ modulo $p$. [Lean residue checks](../OrdinaryPacket234446.lean)

The prime $p$ is totally ramified in $K_n$. In the full field every conjugate of $\varpi_n$ starts with $X^{p-1}$, since substituting $\zeta\mapsto\zeta^a$ scales this leading term by $a^{p-1}=1$ in the residue field. The product starts with $X^e$, and the shifted cyclotomic equation gives $X^e/p\equiv-1\pmod X$. Thus the ordinary integer norm satisfies
\[
v_p\bigl(\operatorname{Nm}_{K_n/\mathbb Q}(\mathcal A_n)\bigr)=5,
\qquad \frac{\operatorname{Nm}_{K_n/\mathbb Q}(\mathcal A_n)}{p^5}\equiv-24b_{p,n}\pmod p.
\]
The cyclic lattice $\mathbb Z_p[G_n]\eta_n$ is isomorphic to $R_n=\mathbb Z_p[Y]/\Phi_{p^n}(Y)$ by $Y\mapsto\gamma$. The norm relation gives this map and it becomes injective over $\mathbb Q_p$ since its source is a field after inverting $p$ and the image of $1$ is nonzero. The norm transfer vanishes on this lattice and the ordinary unit remains a unit of $R_n$. Since $Y-1$ is a uniformizer of $R_n$, the sublattice generated by $\mathcal A_n$ has index precisely $p^4$.

## The complex limits of the same traces

For a positive integer $r$ prime to $p$, write $\mathcal A_n(r)=\sigma_r\mathcal A_n$. In the complex embedding,
\[
\mathcal A_n(r)=\sum_{a\in(\mathbb Z/q)^\times}\theta(a)\sum_{\delta\in\Delta}\exp(2\pi i r\delta a/q).
\]
The inner sum is a real even function of $a$, so the symbol's real part can be replaced by the full complex symbol. Normalize by $\varphi(q)$. The contribution of the fixed frequency corresponding to $\delta=-1$ tends to $2a_r/(\omega^+ r)$, where $a_r$ is the $r$th Fourier coefficient of the normalized newform. The other fixed sign contributes zero in the full complex symbol. Every remaining Teichmüller element gives a vanishing contribution, as follows. [Additive Fourier estimates](mazur-tate-additive-limit.md)

In the direct Ramanujan sum, let $m_0$ be the least positive representative of the frequency $-r\delta$ modulo $q/p$. Its coefficient in the smoothed series is bounded by a constant times $m_0^{-3/8}$, and the remaining direct terms are $O(q^{-1/16})$ uniformly, since their indices are at least $j q/p$ for successive positive integers $j$. The dual Kloosterman term is $O(q^{-3/16})$ uniformly because the frequency is a unit. For $\delta\ne\pm1$, the root of unity $-\delta$ has a cyclotomic minimal polynomial $C$ of degree $d\le4$ at both primes. The nonzero integer $r^d C(m_0/r)$ is divisible by $q/p$ and is bounded in absolute value by a constant times $(m_0+r)^d$. For $r\le q^{1/16}$ this gives $m_0\gg q^{1/4}$ for all sufficiently large $q$, uniformly in that range. For the fixed negative frequency the least representative is $q/p-r$. This proves the uniform estimate
\[
\frac{\mathcal A_n(r)}{\varphi(q)}=\frac{2a_r}{\omega^+ r}+O(q^{-1/16}),\qquad 1\le r\le q^{1/16},\quad p\nmid r.
\]
The error from the single direct smoothing factor $e^{-2\pi r q^{-3/2}}$ fits this bound as well.

Define $J_m=\int_1^\infty e^{-2\pi m t/\sqrt{234446}}(\log t)^2\,dt$ and $w_p(r)=\omega^+ r\sum_{j\ge0}a_{p^j}J_{p^jr}$. These weights decay exponentially in $r$ by the local Hasse recurrence and the defining integral. Using multiplicativity at $p$ gives the single-limit identity
\[
\Lambda''(1)=\lim_{n\to\infty}\sum_{\substack{r\ge1\\p\nmid r}} w_p(r)\frac{\mathcal A_n(r)}{\varphi(q)}.
\]
The estimate above is summable against the weights. For $r>q^{1/16}$, use $|\mathcal A_n(r)|/\varphi(q)\ll\log q$ uniformly. Indeed, the continued-fraction path from $\infty$ to $a/q$ decomposes the modular symbol into $O(\log q)$ unimodular symbols. These are bounded because the subgroup $\Gamma_0(N)$ has finite index and the invariant differential gives finitely many such integrals. The tail is therefore exponentially small in $q^{1/16}$. This proves the limit with error $O(q^{-1/16})$. [Folded Mellin weights](mazur-tate-additive-limit.md)

There is an exact formula for the second moment of the conjugates. For an arbitrary real coefficient vector $u$ on $G_n$, put $V(u)=\sum_{j\in G_n}u_j\gamma^j\eta_n$ and let $\overline u$ be its push-forward to $G_{n-1}$. The trace pairing on two vectors $u,v$ is
\[
\sum_\sigma \sigma(V(u))\sigma(V(v))
=q\sum_{j\in G_n}u_jv_j-p^n\sum_{j'\in G_{n-1}}\overline u_{j'}\overline v_{j'}.
\]
Here $\sigma(V(u))$ means applying $\sigma$ to each algebraic period, with the real coefficients held fixed. Expand in the additive characters, using all unit frequencies and dividing by the multiplicity $p-1$. The Ramanujan sum at an exponent difference $k$ is $q\mathbf 1_{k\equiv0\bmod q}-p^n\mathbf 1_{k\equiv0\bmod p^n}$. The first term contracts the full coefficient vectors. The second contracts their push-forwards along the top reduction map, proving the identity. In particular the trace form on $\mathbb Z[G_n]\eta_n$ has one block $qI_{p-1}-p^n\mathbf 1\mathbf 1^{\mathsf T}$ for each element of $G_{n-1}$, using $p-1$ of the $p$ lifts as a basis. The determinant of one block is $q^{p-2}p^n$. Therefore the $p$-adic valuation of the trace-form determinant is $p^{n-1}((n+1)(p-1)-1)$ on that lattice, and is exactly eight larger on $\mathbb Z[G_n]\mathcal A_n$ by the local index $p^4$.

In fact $\mathbb Z[G_n]\eta_n=\ker(\operatorname{Tr}_{K_n/K_{n-1}}\!:\mathcal O_{K_n}\to\mathcal O_{K_{n-1}})$. To see this, take the orthogonal direct sum of the primitive lattice with $\mathcal O_{K_{n-1}}$ inside $\mathcal O_{K_n}$. Its lower trace form acquires a scalar $p$, contributing $p^{n-1}$ to the determinant exponent. The conductor–discriminant formula gives $|\operatorname{disc}K_n|/|\operatorname{disc}K_{n-1}|=p^{(n+1)p^{n-1}(p-1)}$, since there are $p^{n-1}(p-1)$ new characters, all of conductor $p^{n+1}$. Thus the orthogonal sum has exactly the field discriminant and index one. The primitive lattice is the full integral trace kernel, with $p$-primary index exactly $p^4$ for the lattice arising from the modular symbols. [Global class field theory and the conductor–discriminant formula](https://math.mit.edu/classes/18.785/2015fa/LectureNotes21.pdf)

Applied to the actual packet coefficients, the same second-moment identity gives
\[
\frac1{[K_n:\mathbb Q]}\sum_{\sigma:K_n\hookrightarrow\mathbb C}
\left|\frac{\sigma(\mathcal A_n)}{\varphi(q)}\right|^2\ll\frac{(\log q)^2}{q}.
\]
Indeed the subtracted term in the exact formula is nonnegative and each packet coefficient is $O(\log q)$. The exact $p$-part of the normalized norm is $p^{5-np^n}$. These facts explain how small conjugates can coexist with the fixed-frequency nonzero limit and the fourth augmentation. The remaining comparison for weak BSD is to establish exact vanishing for the signed real weights $w_p(r)$.

## Valuation filtration of the primitive trace kernel

The trace form gives a valuation formula for the additive algebraic integers at any odd prime, including the supersingular prime 3. Use the same wild tower $K_n$ with $G_n=\langle\gamma\rangle$ and $\eta_n=\operatorname{Tr}_{\mathbb Q(\zeta_{p^{n+1}})/K_n}(\zeta_{p^{n+1}})$. Write $F_n$ for the completion of $K_n$ at its unique prime over $p$ and $\mathfrak m_n$ for its maximal ideal. The Gram and conductor–discriminant calculation for $P_n=\mathbb Z[G_n]\eta_n$ applies to every odd prime. Thus $P_n\otimes\mathbb Z_p$ is the kernel of the integral trace $\mathcal O_{F_n}\to\mathcal O_{F_{n-1}}$, and as a cyclic module it is $\mathbb Z_p[Y]/\Phi_{p^n}(Y)$ with $Y$ acting as $\gamma$. This coefficient ring is a discrete valuation ring with uniformizer $T=Y-1$ by the shifted Eisenstein polynomial. [Conductor–discriminant formula](https://math.mit.edu/classes/18.785/2015fa/LectureNotes21.pdf)

Write $D_n$ for the exponent of the different of $F_n/\mathbb Q_p$ in $\mathfrak m_n$-units. Since the extension is totally ramified, $D_n$ is the discriminant exponent. The primitive characters at layer $j$ have conductor $p^{j+1}$ and there are $(p-1)p^{j-1}$ of them. Therefore
\[
D_n-D_{n-1}=(n+1)(p-1)p^{n-1},\qquad D_0=0.
\]
By transitivity of the different the relative different exponent is $\delta_n=D_n-pD_{n-1}$. It starts at $\delta_1=2(p-1)$ and $\delta_n-\delta_{n-1}=(p-1)p^{n-1}$ for $n\ge2$, so $\delta_n=p^n+p-2$.

For $k\ge0$, put $J_k=\operatorname{Tr}_{F_n/F_{n-1}}(\mathfrak m_n^k)$ and $P_{n,k}=(P_n\otimes\mathbb Z_p)\cap\mathfrak m_n^k$. One has
\[
J_k=\mathfrak m_{n-1}^{\lfloor(k+\delta_n)/p\rfloor}.
\]
Indeed containment of $J_k$ in $\mathfrak m_{n-1}^s$ is equivalent to integrality of the traces of $\pi_{n-1}^{-s}\mathfrak m_n^k$, where $\pi_{n-1}$ is a uniformizer. This is an ideal of $\mathcal O_{F_n}$ up to a power of the uniformizer. Trace integrality on it is thus equivalent to containment in the inverse different $\mathfrak m_n^{-\delta_n}$. This inequality is $k-ps\ge-\delta_n$, proving the formula. The kernel in the resulting exact sequence of successive quotients gives
\[
0\longrightarrow P_{n,k}/P_{n,k+1}\longrightarrow
\mathfrak m_n^k/\mathfrak m_n^{k+1}\longrightarrow J_k/J_{k+1}\longrightarrow0.
\]
The right quotient has order $p$ exactly at $k\equiv1\pmod p$ and order one at all other levels. Thus the graded quotient of the trace kernel is one-dimensional over $\mathbb F_p$ at each of the other levels, and zero at levels congruent to 1. [Lean check of the floor and parity at 3](../OrdinaryPacket234446.lean)

Each $P_{n,k}$ is stable under the cyclic Galois action, so it is an ideal times $P_n\otimes\mathbb Z_p$ in the coefficient ring above. Each step with nontrivial quotient increases its $T$-exponent by one. Consequently, if a packet has exact order $d=(p-1)a+r$ in the primitive coefficient ring, with $0\le r<p-1$, then its additive algebraic integer has exact valuation in $\mathfrak m_n$-units
\[
k(d)=\begin{cases}pa&r=0,\\pa+r+1&r>0.\end{cases}
\]
In fact $k(d)$ is the $d$th level with a nontrivial graded quotient, starting with level zero. A vector with primitive coefficient of order $d$ lies in the corresponding filtration term and has nonzero image in that graded quotient. This recovers $k(4)=5$ at $p=11,13$.

At $p=3$ the exact orders $d_n$ of the genuine packets are even, since $3^n\equiv3\pmod 8$ at odd $n$ and $3^n\equiv1\pmod 8$ at even $n$. Hence for all $n\ge3$,
\[
v_3(\mathcal A_n)=\frac{3d_n}{2\cdot3^n}=\frac{d_n}{\varphi(3^n)},\qquad
v_3\bigl(\operatorname{Nm}_{K_n/\mathbb Q}(\mathcal A_n)\bigr)=\frac{3d_n}{2}.
\]
The latter uses residue degree one. In particular the valuation of the norm of $\mathcal A_n/\varphi(3^{n+1})$ is $3d_n/2-n3^n$. The two-step recurrence $d_{n+2}-d_n=2\cdot3^n$ moreover gives
\[
\frac{\operatorname{Nm}_{K_{n+2}/K_n}(\mathcal A_{n+2})}{27\mathcal A_n}
\in\mathcal O_{F_n}^{\times}.
\]
This follows because the ordinary $3$-adic valuation of the relative norm is $9v_3(\mathcal A_{n+2})$, whose difference with $v_3(\mathcal A_n)$ is exactly three. These valuations describe the same additive algebraic integers used to obtain the real derivative at the supersingular prime. [Exact supersingular packets and their real limit](supersingular-packet-234446.md)

### Unit residues at 3

Let $b_n\in\mathbb F_3^\times$ be the first nonzero coefficient of $\Theta_n\bmod3$. The initial values are $b_3=1$, $b_4=2$, and $b_{n+2}=-b_n$. The uniformizer $\pi_n=\eta_n-2$ has, in the full cyclotomic field with $X=\zeta_{3^{n+1}}-1$, the expression $X^2/(1+X)$. We now show that $\mathcal A_n/\pi_n^{3d_n/2}$ has residue $2b_n$.

For an even integer $d=d_n$ it suffices to find the coefficient of $X^{3d}$ in $T^d\eta_n$ modulo 3. This degree is below $2\cdot3^n$, where the shifted cyclotomic relation begins modulo 3. Write $Z_j=(4^j-1)/3$ for $j\ge0$. In characteristic 3 the powers $\zeta^{4^j}$ and $\zeta^{-4^j}$ are $(1+X)(1+X^3)^{Z_j}$ and $(1+X)^2(1+X^3)^{-Z_j-1}$. Their coefficient sum at degree $3d$ is $\binom{Z_j}{d}+\binom{-Z_j-1}{d}$. Since $d$ is even, the second binomial equals $\binom{Z_j+d}{d}$. Applying $T^d$ gives the $d$th forward difference of this coefficient sum evaluated at $j=0$.

For each fixed nonnegative shift $c$, the $d$th forward difference of $j\mapsto\binom{Z_j+c}{d}$ is 1 modulo 3 at zero. To see this, use base-3 digits $j_i,d_i$. The congruence $4^{3^i}\equiv1+3^{i+1}\pmod{3^{i+2}}$ follows by cubing, so digit $i$ of $Z_j+c$ is $j_i$ plus a function of the lower digits, modulo 3. Lucas's theorem writes the forward difference as a sum over $0\le j_i\le d_i$ of the product of digit factors. The factor at digit $i$ consists of the binomial weight $(-1)^{d_i-j_i}\binom{d_i}{j_i}$ and a polynomial in $j_i$ of degree $d_i$ with leading coefficient $1/d_i!$. Summing first in the highest digit gives 1 by the elementary leading-term identity for forward differences. The factors at lower digits are independent of that digit, so descending in order gives 1 for the whole sum. Applying this at shifts $0$ and $d$ gives the leading coefficient 2 for $T^d\eta_n$. Multiplication by the primitive unit in $\Theta_n=T^{d_n}U_n$ multiplies this residue by $b_n$, because the $T$-multiple of the unit lies in the next trace-kernel filtration step.

The uniformizers satisfy $\operatorname{Nm}_{F_{n+2}/F_n}(\pi_{n+2})=\pi_n$ and $\operatorname{Nm}_{F_n/\mathbb Q_3}(\pi_n)=-3$. Indeed $-\pi_n=(1-\zeta)(1-\zeta^{-1})$ and the cyclotomic relative norm sends each factor to its lower-layer analogue. The sign is preserved because the degrees are odd. Consequently, with $\nu_n=3d_n/2$,
\[
3^{-\nu_n}\operatorname{Nm}_{K_n/\mathbb Q}(\mathcal A_n)
\equiv (-1)^{\nu_n}2b_n\equiv1\pmod3 .
\]
The last equality holds at depths three and four, and going up two layers flips both signs. There is also the relative congruence
\[
\frac{\operatorname{Nm}_{K_{n+2}/K_n}(\mathcal A_{n+2})}{27\mathcal A_n}
\equiv1\pmod{\mathfrak m_n}.
\]
In fact $\pi_n^{3^n}/3$ has residue $-1$ because the conjugates of a uniformizer have the same leading residue under the wild action, and its total norm is $-3$. The ratio in the display has residue $(-1)^3 b_{n+2}/b_n=1$. This gives a principal unit in the two-step relative norm relation for each parity.

### The first exact norm obstruction

Put $V_n=(-1)^{\nu_n}\mathcal A_n/\pi_n^{\nu_n}$, a local principal unit of absolute norm $N_n=3^{-\nu_n}\operatorname{Nm}_{K_n/\mathbb Q}(\mathcal A_n)$. At depth three the exact integer norm satisfies
\[
N_3\equiv406=1+5\cdot81\pmod{729}.
\]
This comes from a degree-27 determinant. If $M_n(X)$ is the minimal polynomial of $\pi_n$, then $M_0=X+3$ and $M_n(X)=M_{n-1}(X(X+3)^2)$, by $\pi_{n-1}=\pi_n(\pi_n+3)^2$. Write $\mathcal A_3$ as a polynomial in $\pi_3$ by using $z^k+z^{-k}$ with $z+z^{-1}=X+2$ and its order-two recurrence. In the reduced polynomial, each coefficient of degree below $\nu_3=21$ is divisible by 3, since its power of $\pi_3$ would otherwise give a distinct valuation below 21. Write the reduced polynomial as $X^{21}B+3C$ with $\deg C<21$. Put $U=(M_3-X^{27})/3$. Then in the local field,
\[
\frac{\mathcal A_3}{\pi_3^{21}}=\frac{BU-X^6C}{U},
\qquad \operatorname{Nm}(U)=1,
\]
where the norm identity follows from $U(\pi_3)=-\pi_3^{27}/3$ and $\operatorname{Nm}(\pi_3)=-3$. The replay represents each coefficient before division by 3 modulo $2187$. After division it computes the multiplication determinant for $BU-X^6C$ on the power basis modulo 729. This element is a unit, so the matrix is invertible modulo 3 and each column admits a unit pivot after the previous eliminations. The determinant is 323 modulo 729. Multiplying by $(-1)^{21}$ gives 406. [Exact determinant replay](cyclotomic-trace-norm-234446.py) · [Lean reductions](../OrdinaryPacket234446.lean)

For any local unit of $F_j$, its absolute norm is congruent to $\pm1$ modulo $3^{j+1}$. For a global integer prime to 3 this follows from factorization of its ideal. For every prime over a rational prime $\ell\ne3$, the absolute residue degree $f$ is the order of the image of $\ell$ in $(\mathbb Z/3^{j+1})^\times/\{1,-1\}$, so $\ell^f\equiv\pm1\pmod{3^{j+1}}$. Multiplying the ideal-norm factors and allowing the sign gives the assertion. Global integers are dense in $\mathcal O_{F_j}$, and the norm is continuous, so the same congruence holds locally. In particular $V_3$ cannot be a relative norm from $F_4$, since by transitivity its absolute norm would be $\pm1$ modulo 243, whereas $406\equiv163\pmod{243}$. A relative preimage of a unit would itself be a unit because the relative residue degree is one. Also $N_5\equiv1\pmod{729}$ by the depth-five congruence and its residue modulo 3. Thus the principal unit $\operatorname{Nm}_{F_5/F_3}(\mathcal A_5)/(27\mathcal A_3)$ has absolute norm $N_5/N_3\equiv325\pmod{729}$ and is different from one. [Cyclotomic Frobenius and residue degrees](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf)

### A translate with a nonzero real pairing

The norm constraints are unchanged under a fixed compatible Galois translation of the additive integers. Absolute norms are identical. Relative norms and their quotients are translated by the same Galois action, which preserves the maximal ideal and all its powers. The primitive coefficient's order and first residue are unchanged because the translating group element has augmentation one. Nevertheless, an explicit translate gives a nonzero limit with the real weights of this same curve.

Take $\ell=337$. The short model reduces to $Y^2=X^3+81X+43$ modulo this good prime. Euler's criterion counts 337 affine points, so $a_{337}=0$. The fixed-frequency limit used for the real pairing has the same form for $p=3$ with either of the two tame signs. With $H(s)$ denoting its limit when $\mathcal A_n$ is replaced by $\sigma_s\mathcal A_n$, the Hecke identity $a_{\ell r}=a_\ell a_r-\ell a_{r/\ell}$ gives
\[
H(337)=-2\sum_{m\ge1} a_m J_{337m}<0.
\]
Here $a_{r/\ell}=0$ if $\ell\nmid r$, and folding the $3$-power coefficients is precisely the definition of the real weights $w_3$. Since $\alpha_0=2\pi/\sqrt N>1/80$, the number $x=e^{-337\alpha_0}$ is smaller than $1/16$. The bound $J_{337m}\le x^{m-1}J_{337}$ and $|a_m|\le m^2\le4^{m-1}$ give a tail of absolute value at most $J_{337}/3$ after the positive first term. Thus the norm data alone permit a strictly negative pairing with the target weights. A proof of the exact unshifted limit needs a condition sensitive to the position of the conjugates in real embedding coordinates. [Shifted Hecke pairing](cyclotomic-trace-dual-234446.md) · [Lean finite count](../OrdinaryPacket234446.lean)
