# Exact ordinary coefficients from the rank-zero trace-dual basis

The ordinary ratio attached to the two $3$-torsion orbits of the auxiliary curve can be recovered by field traces against a basis obtained from the rank-zero twist. In this basis the first four low-degree tests give algebraic numbers in the fixed field $\mathbb Q(i)$ with increasing ordinary divisibility. At $13$ a phase correction makes the balanced quadratic test rational. The weights in the complex reconstruction have a different kernel, calculated below. [Two-orbit ordinary measures](congruent-3torsion-ordinary-57715.md) · [Local complex reconstruction from central values](congruent-central-wild-averages-57715.md)

## Global descent of the normalized companion packet

Use $K=\mathbb Q(i)$, $d=57715$, $M=4d$ and $E'=E^{(-3)}$. For $p=13,29$, let $\beta=\alpha^{m+1}$ be the ordinary étale isogeny parameter, and let $G_m$ denote the principal unit quotient of order $N_m=p^m$. Write $F_O$ and $D_p=F_{P_+}-F_{P_-}$ for the origin and the difference of the translated measures, tested on principal unit characters. Normalize the two finite group-ring packets by prescribing their character values
\[
X_m(\chi)=\frac{\chi(M)}{\sqrt d}F_O(\chi),\qquad
Y_m(\chi)=-\frac43\frac{\chi(3M)}{\sqrt{3d}}D_p(\chi).
\]
The factors involving $M$ are translations of the finite group ring. On nontrivial characters these formulas give $X_m(\chi)=(2M/(\Omega\sqrt d))L(\bar\psi\eta_\chi,1)$ and $Y_m(\chi)=(2M/(\Omega\sqrt{3d}))L(\overline{\psi'}\eta_\chi,1)$. The value $Y_m(1)$ is an ordinary unit by the explicit rank-zero companion calculation. At the trivial character the formula defining $X_m$ gives zero. [Finite character formula and unit factors](congruent-3torsion-ordinary-57715.md#a-period-free-ratio-and-nonvanishing-of-the-tame-denominator)

These choices remove the tame Galois actions on the group-ring coefficients over $K$. In fact the finite primary character has conductor $(1+i)^3$, and the $(1+i)^3$-torsion of $E_0$ is $K$-rational. On the isomorphic model $y^2=x^3-x$, its eight points consist of the four $2$-torsion points and the four halves of $(0,0)$ with $x=\pm i$, $y=\pm(1\mp i)$. For $x=i,y=1-i$ the doubling slope is $-(1+i)$ and its double is $(0,0)$, with the other cases following by sign and conjugation. Thus the primary character does not contribute to $g_M(\sigma)$ for $\sigma$ fixing $K$. The remaining residue character on $A^+$ is the quadratic character of $\sqrt d$ over $K$: $\chi_d(\mathrm Ng_M(\sigma))$ equals $\chi_d$ of the cyclotomic determinant, by the Weil pairing, and $K$ contains $i$. The difference of the two tame orbits also contributes the character of $\sqrt3$. Dividing as above consequently removes both signs. [Residue covariance](congruent-3torsion-ordinary-57715.md#galois-descent-of-the-ratios) · [Lean doubling-coordinate calculation](../CongruentLogPeriods.lean)

Let $K_m$ be the subfield of the $\beta$-torsion field of $E_0$ obtained by projecting the Galois action onto principal units. It is cyclic of degree $N_m$ over $K$ because the arithmetic Frobenius $\sigma$ at the chosen prime acts by the local unit $b$ whose principal part generates the quotient. This prime is unramified and has residue degree $N_m$ in $K_m/K$. After the preceding tame descent, the coefficients of $X_m,Y_m$ are in $K_m$. Their ordinary valuations are nonnegative. For the principal generator $\gamma=\langle b\rangle$ of $G_m$, the coefficients at $\gamma^j$ are the $\sigma^j$ conjugates of the coefficients at the identity. In particular the global trace $K_m\to K$ agrees in the chosen embedding with the local unramified trace to $\mathbb Q_p$. [Frobenius generator at both primes](congruent-central-wild-averages-57715.md#exact-ordinary-coefficients-of-these-first-moments)

## An exact integral normal basis and dual extraction

Let $\theta_m$ and $\beta_m$ be the identity coefficients of $Y_m$ and $X_m$. The sum of the $\sigma$ conjugates of $\theta_m$ is the unit $Y_m(1)$. In the residue field, $(\sigma-1)^{N_m-1}$ is $\sum_{j=0}^{N_m-1}\sigma^j$, since $N_m$ is a power of $p$. Hence it is nonzero on the reduction of $\theta_m$, while $(\sigma-1)^{N_m}$ is zero. The reduction of the cyclic orbit spans a space of dimension $N_m$, and the integral orbit of $\theta_m$ therefore gives an integral normal basis of the local unramified extension. The global trace pairing over $K$ has a unique dual element $\omega_m\in K_m$ with
\[
\operatorname{Tr}_{K_m/K}(\omega_m\sigma^{-j}\theta_m)=\delta_{j,0}.
\]
It is integral at the chosen prime because the normal basis is integral and the unramified trace pairing is perfect. The Fourier resolvents satisfy the exact identity
\[
\left(\sum_{j=0}^{N_m-1}\chi(\gamma)^j\sigma^j\theta_m\right)
\left(\sum_{k=0}^{N_m-1}\chi(\gamma)^{-k}\sigma^k\omega_m\right)=1,
\]
by grouping terms with fixed $j-k$ and taking traces. Thus the companion weights in the dual basis really use the reciprocal of its central values, rather than merely a bounded approximation to an inverse.

Write the exact quotient in the principal group ring as $X_m/Y_m=\sum_j r_{m,j}\gamma^j$. It exists over $K$ by the basis calculation, since the resolvents of $Y_m$ are nonzero. At the chosen ordinary prime it is integral and is the finite projection of $\sqrt3 J_p(T)\in T^4\mathbb Z_p[[T]]$ in the variable $T=\gamma-1$. A change from the generator $1+p$ only multiplies $T$ by a unit. Convolution of the two packets at the identity and the dual basis therefore give
\[
r_{m,j}=\operatorname{Tr}_{K_m/K}(\beta_m\sigma^{-j}\omega_m),\qquad
\sum_{j=0}^{N_m-1}\binom jr r_{m,j}\equiv0\pmod{p^m}\quad(0\le r\le3).
\]
Indeed the congruences are the first coefficients of the polynomial representative of the quotient in $T$, since $((1+T)^{p^m}-1)$ has coefficients divisible by $p^m$ through degree three. These finite traces preserve the ordinary fourth-order information and put their coefficients in the fixed number field. [Order four for the period-free quotient](congruent-3torsion-ordinary-57715.md#galois-descent-of-the-ratios)

## The companion determinant at both primes over $p$

Let $\mathfrak p$ be the chosen ordinary prime, so $\alpha$ is a unit there, and put $\mathcal D_m=\prod_{\chi\in\widehat G_m}Y_m(\chi)$. This is the determinant of multiplication by $Y_m$ on $K_m[G_m]$. It belongs to $K^\times$: Frobenius multiplies each factor by $\chi(\gamma)^{-1}$ when extended to fix the character values, and the product of those roots of unity is $1$. Such an extension exists because the unramified extension at $\mathfrak p$ and the totally ramified cyclotomic extension are disjoint. All factors are units at $\mathfrak p$.

For $\chi$ of exact order $p^k$ with $k\ge1$, the primitive Gauss sum $\tau_{\alpha^{k+1}}(\chi)$ is in $\mathbb Q(\zeta_{p^{k+1}})$, since its additive character is obtained from $\operatorname{Re}(x\overline{\alpha}^{k+1})/p^{k+1}$. Its squared absolute value is $p^{k+1}$ by finite Fourier orthogonality for primitive characters. Complex conjugation preserves the unique prime above $p$ in this cyclotomic field, so the Gauss sum has valuation $(k+1)/2$ with $v_p(p)=1$. The center functional equation for $E'$ expresses $\overline{Y_m(\chi)}$ as $Y_m(\chi)\psi'((\alpha^{k+1}))/\tau_{\alpha^{k+1}}(\chi)$ times a root of unity. Here the real complex normalization cancels, $\psi'((\alpha^{k+1}))$ is a unit at $\mathfrak p$, and conjugation changes the direct character to its complementary-axis character. Thus $v_{\mathfrak p}(\overline{Y_m(\chi)})=-(k+1)/2$. For the trivial character the explicit value $Y_m(1)=\frac{8192}{3}(1-\varepsilon_p u^{-1})$ has valuation $-1$ at $\bar{\mathfrak p}$, because $u\bar u=p$. Consequently
\[
v_{\mathfrak p}(\mathcal D_m)=0,\qquad
v_{\bar{\mathfrak p}}(\mathcal D_m)
=-1-\frac12\sum_{k=1}^m(k+1)\varphi(p^k)
=-\frac{(m+1)p^m+1-(p^m-1)/(p-1)}2.
\]
This makes the determinant asymmetry of the companion packet explicit. [Complementary-axis Gauss factor](congruent-spectral-isogeny-57715.md#finite-twists-on-both-cm-axes)

## A rational quadratic test at $13$ and its precise scale

At $p=13$ the finite character quotient $P_m(\chi)=X_m(\chi)/Y_m(\chi)$ obeys $\overline{P_m(\chi)}=\chi(3)P_m(\chi)$. This follows by conjugating the ideals and applying the ratio of the two functional equations at the center. The tame sign there is $\chi_3(13)^n=1$. The identity holds also at the trivial character. Consequently $\chi(3)^{1/2}P_m(\chi)$ is real in the complex embedding, where the square root is the unique one of $p$-power order. This is another group-ring translation and preserves ordinary order four. If $h_{m,j}\in K$ are the coefficients of the translated quotient, then $\overline{h_{m,j}}=h_{m,-j}$ by Fourier inversion. The balanced quadratic moment
\[
Q_m=\sum_{j=0}^{N_m-1}[j]_{N_m}^{2} h_{m,j}\in\mathbb Q,
\qquad v_{13}(Q_m)\ge m
\]
is therefore rational, with the indicated divisibility from the ordinary binomial tests. Here $[j]_{N_m}$ is the unique representative between $-(N_m-1)/2$ and $(N_m-1)/2$. [Ratio functional equation](congruent-3torsion-ordinary-57715.md#what-can-be-recovered-by-complex-limits-of-the-same-characters)

The divisibility bound is sharp for general even ordinary series of order four, even with this balanced weight. Take the bounded measure with series $T^4(1+T)^{-1/2}$, and average it with its reflection under $X\mapsto X^{-1}$, $X=1+T$. Reflection leaves the balanced even test unchanged. In the quotient of order $N=p^m$ the untranslated representative of $-1/2$ is $(N-1)/2$. The five terms in the fourth difference have this starting point, with the later four wrapping around the balanced interval. The balanced square sum is exactly $-N$, by expanding the five squares. Thus ordinary order four alone gives divisibility $p^m$ for this test. The real-circle normalization divides the square weights by $N^2$, so this ordinary congruence does not grow after that normalization. [Lean balanced-square calculation](../CongruentLogPeriods.lean)

## Cancellation of conjugate-prime denominators in the quotient

At $13$, $\overline{h_{m,j}}=h_{m,-j}$ proves that the translated quotient coefficients are also integral at $\bar{\mathfrak p}$. At $29$ the same phase translation instead gives $\overline{h_m(\chi)}=s_k h_m(\chi)$ on characters of order $p^k$, where $s_k=(-1)^{k+1}$ comes from the conductor exponent in the ratio functional equation. The value at the trivial character is zero.

In $K[G_m]$ write $e_{m,k}=p^{-(m-k)}\sum_{t=0}^{p^{m-k}-1}\gamma^{t p^k}$. Multiplication by this idempotent projects onto characters of order dividing $p^k$. Let $\iota$ invert the elements of $G_m$ and let the bar on a group-ring element conjugate its coefficients. Fourier inversion gives
\[
\overline{\iota(h_m)}=s_m h_m+\sum_{k=1}^{m-1}(s_k-s_{k+1})e_{m,k}h_m.
\]
For an index $j$, the coefficient of $e_{m,k}h_m$ is $p^{-(m-k)}h_{k,j\bmod p^k}$ by compatibility of the finite packets. The normalized series of $h_m$ at the chosen prime has unit quartic coefficient, which follows from the unit quartic for the origin measure and the unit companion denominator. At level one its reduction in $\mathbb F_p[T]/(T^p)$ is therefore nonzero. For $m\ge2$, after multiplying the formula by $p^{m-1}$, only the $k=1$ term can survive mod $p$, and that term is twice the repeated coefficient vector of $h_1$. It follows at $29$ that
\[
\min_j v_{\bar{\mathfrak p}}(h_{m,j})=-(m-1)\qquad (m\ge1),
\]
using the nonzero reduction of $h_1$ also when $m=1$. This is the precise arithmetic cost of the alternating conductor sign, despite the cancellation of the Gauss sums in the ratio. [Ratio functional equation](congruent-3torsion-ordinary-57715.md#what-can-be-recovered-by-complex-limits-of-the-same-characters) · [Unit quartic at $29$](congruent-log-norm-measures-57715.md#multiplicative-character-sums-and-the-central-katz-restriction)

## The trace-extracted coefficients in the complex reconstruction

At $13$, let $W_{m,z}(\chi)$ be the central-value reconstruction weights on Gaussian ideals of norm at most $Q^{1/16}$ prime to both primes over $13$. The analytically reconstructing complex expression, with the fixed $\sqrt3$ scale, is exactly the pairing $\sum_j r_{m,j} B_{m,z}(j)$ where
\[
B_{m,z}(j)=\frac{\mathbb E_m W_{m,z}(\chi)Y_m(\chi)\chi(\gamma)^j}
{\mathbb E_m W_{m,z}(\chi)Y_m(\chi)}.
\]
It converges to $\sqrt3 L(E,z)/L(E',z)$ on a small disk about $1$. This uses the proven convergence of the ratio of central first moments and is valid even when individual complex character ratios vary widely. The same $r_{m,j}$ occur in the exact ordinary trace congruences.

For each fixed signed integer $j$ this complex kernel has an explicit limit. Let $\pi_0$ be the Gaussian Frobenius generator of $\mathfrak p$ on $E_0$, which represents $\gamma$ on the principal label quotient; set $\ell=\bar\psi'((\pi_0))/p$. In the first moment, inserting $\chi(\gamma)^j$ changes the test ideal generator from $a$ to $a\pi_0^{-j}$. If $j\le0$ the new integral ideal has diagonal coefficient equal to the old one times $\ell^{-j}$. If $j>0$ it is fractional, as $a$ was taken prime to $p$, and there is no Gaussian-unit diagonal. The remaining direct terms and the averaged dual term have the same power saving as before for each fixed $j$: multiply the congruence by a fixed power of $\pi_0$ before applying the Teichmüller separation bound. This remains uniform for the stated cutoff and for $z$ on a small disk. Thus the limit, with indices taken modulo $N_m$, is
\[
B_{\infty}(j)=\begin{cases}\ell^{-j},&j\le0,\\0,&j>0.\end{cases}
\]
The fourth finite difference on the five fixed labels $-4,-3,-2,-1,0$ is $(1-\ell)^4\ne0$ because $|\ell|=p^{-1/2}$. In particular the finite ordinary tests of degrees through three cannot give the complex reconstruction by identifying their weights with the complex kernel. The exact trace-dual extraction provides both operations on the same coefficients, with the step from one weighted pairing to the other still unresolved. [Gaussian first-moment estimates](congruent-central-wild-averages-57715.md#a-first-moment-over-one-gaussian-axis)
