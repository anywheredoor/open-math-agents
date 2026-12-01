# Real heights of norm-compatible Heegner points for \(E_{57715}\)

The two conjugate regularizations of the genus Heegner points have exactly the same real norm, of order \(r13^{-r}\) in the degree-\(13^r\) layer. Their normalized mixed height has limiting absolute value \(3/\sqrt{10}<1\). Thus combining the two regularizations cannot produce an additional cancellation of their total real height. Pairings across adjacent conductors also recover the Euler factor at 13 directly from these points, completing the ordinary-prime input to the height reconstruction of \(L''(1)\). [Finite-conductor height reconstruction](congruent-heegner-central-height-probe-57715.md) · [Integral primitive lattice](congruent-heegner-relative-bsd-57715.md)

## Exact finite-character norm relations

Let \(p=13\), \(F=\mathbb Q(\sqrt{-2135455})\), \(F_r/F\) the degree-\(p^r\) anticyclotomic layer and \(P_r\) the raw genus-weighted Heegner trace of conductor \(p^{r+1}\), transported to \(E_{57715}(F_r)\). Work modulo torsion. In this note the height is absolute, with its Hermitian extension linear in the first variable. The conductor-one genus trace is zero modulo torsion by Gross–Zagier, since its genus \(L\)-function is \(L(E_{57715},s)L(E_{37},s)\) and both factors vanish at 1. Tracing the conductor-\(p\) point to the maximal class field applies the usual horizontal distribution operator at the split prime, so the genus projection still gives zero. Hence \(P_0=0\) and the trace of every \(P_r\) to \(F\) is zero, by the vertical norm relation
\[
\operatorname{Tr}_{F_r/F_{r-1}}P_r=aP_{r-1}-P_{r-2},\qquad a=a_{13}(E_1)=6,
\]
for \(r\ge2\), with the first step zero after taking the genus trace. The coefficient is that of \(E_1\) because the compatible marked points and their vertical distribution relation are defined on the level-32 branch before twisting. [Ordinary genus trace and norm relation](congruent-heegner-genus-kolyvagin-57715.md#norm-relations-after-twisting) · [Central vanishing of the genus trace](congruent-heegner-genus-full-57715.md#exact-finite-sum)

The two roots of \(X^2-aX+p\) are \(\alpha=3+2i\) and \(\beta=3-2i\). Use these as scalars in the complexified Mordell–Weil group, and put
\[
K_r^\alpha=\alpha^{-r-1}(P_r-\alpha^{-1}P_{r-1}),\qquad
K_r^\beta=\beta^{-r-1}(P_r-\beta^{-1}P_{r-1}).
\]
Both are norm compatible, by the quadratic equation and the factor \(p\) when tracing an old point. If \(\psi\) has exact order \(p^k\) with \(1\le k\le r\), its projection satisfies
\[
e_\psi K_r^\alpha=p^{k-r}\alpha^{-k-1}e_\psi P_k,
\qquad
e_\psi K_r^\beta=p^{k-r}\beta^{-k-1}e_\psi P_k.
\]
Indeed, on the first layer supporting \(\psi\) the previous point has zero projection. At each later step the trace multiplies the same character projection by \(p\). The projection onto the trivial character is zero.

## The two real norms and their mixed height

Write \(q_k=p^{k+1}\). The Gross–Zagier factor from the preceding relative regulator calculation is \(\mathcal G_{q_k}=G/q_k\), where the positive real constant \(G\) depends on the fixed map and field. For \(\psi\) of exact order \(p^k\), it gives \(L'_\psi(1)=\mathcal G_{q_k}p^{2k}\widehat h(e_\psi P_k)\). Thus
\[
\widehat h(e_\psi K_r^\alpha)=\widehat h(e_\psi K_r^\beta)=\frac{L'_\psi(1)}{G p^{2r}}.
\]
Let \(F_0=F_{(1)}(1/2)>0\) and let \(u_0\) be the fixed real number such that \(c_{q_k}=\log Y_{q_k}+c_F=2k\log p+u_0\), in the notation of the normalized Fourier estimate. The unweighted derivative mean in exact order \(p^k\) is \(2F_0 c_{q_k}+O(k^{-1/5})\). Summing over the \(p^k-p^{k-1}\) characters at each order and using orthogonality gives
\[
\widehat h(K_r^\alpha)=\widehat h(K_r^\beta)
=\frac{2F_0}{G}\,p^{-r}\left(2r\log p+u_0-\frac{2\log p}{p-1}+O(r^{-1/5})\right).
\]
Here \(\sum_{k=1}^r k(p^k-p^{k-1})=rp^r-(p^r-1)/(p-1)\). The errors weighted by \(p^k-p^{k-1}\) sum to \(O(p^r r^{-1/5})\), splitting the sum at \(r/2\). [Uniform derivative mean](congruent-heegner-pro13-height-moments-57715.md#the-height-fourier-estimate) · [Common Gross–Zagier factor](congruent-heegner-relative-bsd-57715.md#fourier-determinant-and-the-two-height-normalizations)

Set \(\xi=\beta/\alpha=(5-12i)/13\). Each order-\(p^k\) block contributes to the mixed pairing by its height times \(\xi^{k+1}\). In the sum, put \(j=r-k\). The leading weights are proportional to \((1-1/p)p^{-j}\), and their error in total variation is \(O(1/r)\), by the affine main term above and summation of \((j+1)p^{-j}\). Hence
\[
\frac{\langle K_r^\alpha,K_r^\beta\rangle}{\widehat h(K_r^\alpha)}
=\xi^{r+1}\frac{p-1}{p-\xi^{-1}}+O(1/r),
\qquad \frac{p-1}{p-\xi^{-1}}=\frac{123+9i}{130}.
\]
The last constant has squared modulus \(9/10\), so the two eigenvalues of the normalized Gram matrix are bounded away from zero for large \(r\). In particular, uniformly over complex coefficients \(u,v\),
\[
\widehat h(uK_r^\alpha+vK_r^\beta)\asymp (|u|^2+|v|^2)r p^{-r}.
\]
The root choice and the Hermitian convention only conjugate the displayed mixed factor if interchanged. [Lean check of the rational constants](../HeegnerGenusTower57715.lean)

For example, with the embedding at which \(\alpha\) is the unit root, suppose \(u\in\mathbb Z[i]\) is nonzero and \(uK_r^\alpha+\bar uK_r^\beta\) is a global integral point modulo torsion. Apply \(g^{p^{r-1}}-1\) to project to the exact-order subspace, where the combination is the scalar \(u\alpha^{-r-1}+\bar u\beta^{-r-1}\in\mathbb Q\) times \(C_r\). In the local primitive lattice \(C_r\) is a generator times \((\zeta_{p^r}-1)^3\). Since \(3<\varphi(p^r)\), multiplication by a rational scalar of negative \(p\)-valuation cannot leave it integral. The first term of the scalar is integral at the chosen embedding, so the other forces \(v_p(\bar u)\ge r+1\). Equivalently \(\alpha^{r+1}\) divides \(u\) in \(\mathbb Z[i]\). Thus \(|u|^2\ge p^{r+1}\) and the real height of the integral combination is \(\gg r\). The global point \(2pP_r-6P_{r-1}\) is a combination of this form with \(u=p\alpha^{r+1}\), and has height of order \(r\). Thus the small real norm of the ordinary regularizations by themselves cannot give small real norms of integral points by this trace construction. [Exact primitive lattice index](congruent-heegner-relative-bsd-57715.md#an-integral-point-after-cubic-division)

## The base class in the finite augmentation division

Invert \((g-1)^3\) only on the nontrivial rational characters of the layer. This defines a vector \(Z_r^\alpha=(g-1)^{-3}K_r^\alpha\) with coefficients in \(\mathbb Q(i)\) and zero trivial projection. Let \(z_r\) be the specialization of the integral ordinary generator \(z_\infty\) chosen with \(\kappa_\infty=(g-1)^3z_\infty\), at the embedding at which \(\alpha\) is the unit root. Then \(Z_r^\alpha\) and \(z_r\) have the same nontrivial projections. Norm compatibility of \(z_\infty\) gives \(\operatorname{Tr}_{F_r/F}z_r=z_0\), so their exact difference at this embedding is
\[
Z_r^\alpha=z_r-p^{-r}z_0,
\qquad p^r Z_r^\alpha\equiv-z_0\pmod{p^r(E(F_r)\otimes\mathbb Z_p)}.
\]
The invariant lattice is the base lattice after \(p\)-adic completion, since the tower has no \(p\)-torsion, and it is saturated as the kernel of \(g-1\). The already computed nonzero residue of \(z_0\) therefore stays primitive there. Thus the least power of \(p\) clearing the ordinary denominator of \(Z_r^\alpha\) is exactly \(p^r\). This recovers the base class modulo \(p^r\) from the finite division with algebraic coefficients. At the complex place the augmentation projection is orthogonal to all base points by Galois invariance of the height. Consequently the base class enters through the lattice congruence, while the direct real cross pairing with \(Z_r^\alpha\) is zero. [Primitive base class](congruent-heegner-genus-full-57715.md#transfer-to-e_d-and-exact-order)

The other Gaussian completion has an equally explicit denominator. At the chosen embedding, use \(Z_r^\beta=(g-1)^{-3}K_r^\beta\) on the augmentation space. On an order-\(p^k\) component its multiplier on \(z_r\) is \(\lambda^{k+1}\), where \(\lambda=\alpha/\beta=\alpha^2/p\). Let \(N_k\) be the group-ring norm of the kernel of \(\operatorname{Gal}(F_r/F)\to\operatorname{Gal}(F_k/F)\) and \(e_{\le k}=p^{k-r}N_k\). Then
\[
Z_r^\beta=Tz_r,\qquad T=\sum_{k=1}^r\lambda^{k+1}(e_{\le k}-e_{\le k-1}).
\]
Multiplying by \(p^{r+2}\) and collecting the idempotents gives the integral group-ring element
\[
p^{r+2}T=p\alpha^{2(r+1)}+\sum_{k=1}^{r-1}\alpha^{2(k+1)}(p-\alpha^2)N_k-\alpha^4N_0.
\]
The coefficient of a generator \(g\) of the layer in this element is \(-\alpha^4\), a unit, because \(g\) lies in none of the proper kernels indexed by \(k\ge1\). The vector \(z_r\) generates a free group-ring summand, so the least denominator of \(Z_r^\beta\) at this embedding is exactly \(p^{r+2}\). The denominator ideal of \(Z_r^\alpha\) in the global free Mordell–Weil lattice tensored with \(\mathbb Z[i]\) is accordingly \((\alpha)^{r+2}(\beta)^r\). Away from 13 the inverse of \(g-1\) on the augmentation component is integral because its determinant is \(p^r\), and the two Gaussian scalars are units. This describes both completions of the same global augmentation vector, including the difference between the ordinary and nonordinary denominators.

## Recovering the Euler factor at the conductor prime

Define \(d_{-1}=0\), \(d_0=1\), and \(d_{j+1}=(a/p)d_j-p^{-1}d_{j-1}\) for \(j\ge0\). For every character of exact order \(p^k\), \(e_\psi P_r=d_{r-k}e_\psi P_k\), by the norm relation. Since the two recurrence roots are \(\alpha/p,\beta/p\), one has \(|d_j|\le(j+1)p^{-j/2}\). Put \(S_j=\sum_{h\ge0}d_{h+j}d_h\) for \(j\ge0\). The recurrence gives
\[
S_1/S_0=\frac a{p+1},\qquad S_{j+2}=(a/p)S_{j+1}-p^{-1}S_j.
\]
For the first identity, the term \(\sum_{h\ge0}d_{h-1}d_h\) equals \(S_1\) and \(d_{-1}=0\). Also \(S_0-1=((a/p)^2+p^{-2})S_0-2aS_1/p^2\), so at \(p=13,a=6\) one has \(S_0=1183/960\). These constants determine all conductor-lag height correlations. [Lean check](../HeegnerGenusTower57715.lean)

For a fixed test ideal \(\mathfrak a\) prime to \(2pD_F\), let \(g_{\mathfrak a}\) be its Artin action and let \(R_{\mathfrak a}(1/2)\) be the earlier local Fourier ratio. The sum of heights over the exact-order block \(p^k\), with test factor \(\psi(g_{\mathfrak a})\), is
\[
\frac{p-1}{G}H^{\mathrm{wild}}_{p^{k+1}}(\mathfrak a)
=A k R_{\mathfrak a}(1/2)+O_{\mathfrak a}(1),\qquad A=\frac{4(p-1)F_0\log p}{G}.
\]
The sign of the test factor is immaterial because the averages are real and invariant under conjugation of the ideal. For fixed \(j\ge0\), decompose the mixed height \(\langle g_{\mathfrak a}P_r,P_{r-j}\rangle\) into these blocks, with products \(d_{r-k}d_{r-j-k}\). Absolute exponential decay in \(r-j-k\) gives
\[
\widehat h(P_r)=A r S_0+O(1),\qquad
\frac{\langle g_{\mathfrak a}P_r,P_{r-j}\rangle}{\widehat h(P_r)}
=R_{\mathfrak a}(1/2)\frac{S_j}{S_0}+O_{\mathfrak a,j}(1/r).
\]
When the test ideal is the unit ideal, this is the Euler covariance recurrence at \(p\) for \(E_1\). The target has \(a_p(E_{57715})=-6\) since \((-57715/13)=-1\). Replacing \(P_r\) by \((-1)^r P_r\) multiplies the lag \(j\) by \((-1)^j\); the resulting sequence of target lag moments has first term \(-6/(p+1)\) and recurrence with trace \(-6\). It is exactly the previously obtained split-prime Fourier recurrence, now at the prime used for the conductors. [Fixed-prime Fourier recurrence](congruent-heegner-log-height-57715.md#local-factors-and-the-rank-threshold)

For the first correction, put \(T_j=\sum_{h\ge0}h,d_{h+j}d_h\) and \(\eta=u_0/(2\log p)\). Write \(R=R_{\mathfrak a}(1/2)\) and \(R'=R_{\mathfrak a}'(1/2)\). The block sum above, including the constant term of the uniform Fourier formula, is \(A((k+\eta)R+R'/(2\log p))+O(k^{-1/5})\). Put \(h=r-j-k\) in the mixed height and sum the affine main term. This gives
\[
\frac{\langle g_{\mathfrak a}P_r,P_{r-j}\rangle}{\widehat h(P_r)}
=R\frac{S_j}{S_0}
+\frac{R((T_0/S_0-j)S_j-T_j)+R'S_j/(2\log p)}{S_0(r+\eta-T_0/S_0)}
+O(r^{-6/5}).
\]
The error is uniform for \(j\le r/4\) and \(\mathrm N\mathfrak a\le p^{r/(2M)}\), where \(M=7872\). For \(k\ge r/2\), all these test ideals satisfy the uniform Fourier cutoff, so the error in the numerator is \(O(r^{-1/5})\) after summing the exponentially decreasing lag factors. For \(k<r/2\), the trivial bound on a weighted block by its unweighted height, which is \(O(k+1)\), costs an exponentially small amount because \(r-j-k\ge r/4\). The same computation at \(j=0\) and the unit ideal gives the denominator. The coefficients \(S_j,T_j\) are \(O((j+1)p^{-j/2})\), and the earlier Cauchy bound on \(R'\) is uniform in the ideal.

This permits a second height reconstruction of \(L''(E_{57715},1)\). In the prime-power reconstruction use the signed conductor-lag moments \((-1)^j\langle g_{\mathfrak a}P_r,P_{r-j}\rangle/\widehat h(P_r)\) for the powers \(p^j\), jointly with Galois actions at the other tested split primes. The main terms are exactly the required Euler coefficients by the trace recurrence and its prime-power inverse. With a cutoff \(n\le r^2\), the largest lag is \(O(\log r)\) and every test norm is at most \(r^2\). Summing the errors against the exponential Mellin weights and the same bounds \(\sigma_1(n)\) yields a height pairing \(\mathcal J_r(z)\) with
\[
\mathcal J_r(z)=\Lambda(E,1+z)/c+\frac{\mathcal D_*(z)}{r+\eta-T_0/S_0}+O(r^{-6/5})
\]
locally uniformly in \(z\), for a fixed entire function \(\mathcal D_*\). It also gives \(2\mathcal J_{2r}''(0)-\mathcal J_r''(0)=L''(E,1)+O(r^{-6/5})\) by cancellation of the first correction and Cauchy's formula. This uses only the Heegner lag data at 13, with the twist sign, for the coefficients at that prime. The exact norm recurrence and the lack of cancellation in the full two-root height pairing still leave the cancellation in the weighted Mellin sum open. [Prime-power inversion and Mellin weights](congruent-heegner-central-height-probe-57715.md)
