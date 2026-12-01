# Quadratic twist averages with a rational point prescribed

Let \(E:y^2=x^3-d^2x\) with \(d=57715\). Its rational rank is four and the exact complex analytic alternatives are two and four. One can force every member of a quadratic twist family to have a zero of order at least two, then compute the Euler product to which the family averages converge on the right. The continuation of the limiting product has a simple zero. The same calculation over higher-dimensional Kummer quotients gives Euler products with a prescribed order, including order four for the test curve. [Rank and analytic alternatives](congruent-rank-four-57715.md)

## A rational family with exact zeros at the center

Write \(f(x)=x^3-d^2x\) and \(P_0=(x_0,y_0)=(-56644,2633946)\in E(\mathbb Q)\). Let \(S=\{2,3,5,7,17,19,97\}\) and choose \(M\) supported on \(S\), with \(v_2(M)\ge2v_2(y_0)+3\) and \(v_\ell(M)\ge2v_\ell(y_0)+1\) for odd \(\ell\in S\). For each integer \(t>d\) with \(t\equiv x_0\bmod M\), write \(f(t)=D_t u_t^2\) with \(D_t>0\) squarefree. Then \(D_t\in\mathbb Q_\ell^{\times 2}\) for \(\ell\in S\) by the congruences with \(f(x_0)=y_0^2\). In particular \(D_t\equiv1\bmod8\) and \((D_t,2d)=1\).

The twist \(E_{dD_t}\) has a rational point \((D_t t,D_t^2 u_t)\). It has nonzero second coordinate. The twists are good at 3 and 19 and locally isomorphic to \(E\) there. These are inert Gaussian primes, so the respective reduced groups have orders 4 and 20. Reduction at 3 bounds the prime-to-3 torsion by 4. Reduction at 19 excludes 3-primary torsion. The rational two-torsion already has size 4, so the specified point has infinite order. Coates–Wiles therefore gives \(L(E_{dD_t},1)=0\). Since \(dD_t\equiv3\bmod8\), the functional equation has positive sign and also \(L'(E_{dD_t},1)=0\). [Coates–Wiles theorem and its CM hypotheses](https://math.berkeley.edu/~fengt/1Coates_Rubinfest.pdf) · [Functional equation of the congruent-number twists](https://ora.ox.ac.uk/objects/uuid%3A54d65003-ef94-4a5c-8965-a0a737f42092/files/me532e855d5d68db07530dae062d82528)

One can force a split local twist at any additional finite set of primes by adding the congruences with \(x_0\). A further prime \(\ell\) outside the set can be made to divide \(D_t\) by imposing \(t\equiv\ell\bmod\ell^2\), since then \(v_\ell(f(t))=1\). The Chinese remainder theorem gives parameters meeting all these conditions. This produces distinct twists matching arbitrarily many initial Euler factors of \(E\), while each twist retains the two exact central zeros.

The corresponding curve \(f(t)y^2=f(x)\) over \(\mathbb Q(t)\) has generic rank one. Indeed, after adjoining \(\sqrt{f(t)}\), a section identifies with a rational map \(E\to E\) that is odd under negation. Such a map is an endomorphism followed by translation by a two-torsion point. The rational endomorphism ring of \(E\) is \(\mathbb Z\), as its nontrivial complex multiplication is defined over \(\mathbb Q(i)\). The tautological point comes from the identity map.

## Local means and their limit

For \(\ell\notin S\), set \(a=a_\ell(E)\), \(x=\ell^{1/2-s}\), and \(\lambda=a/\sqrt\ell\). Put
\[
 P_\pm=1\mp\lambda x+x^2,\qquad Q=P_+P_-.
\]
The local factors of \(L(E_{dD_t},s)\) are \(P_+^{-1}\) or \(P_-^{-1}\) at the two unramified squareclasses of \(f(t)\), and 1 if the class is ramified. For Haar-uniform \(t\in\mathbb Z_\ell\), the ramified probability is \(\rho_\ell=3/(\ell+1)\). Indeed, \(f\) has three simple roots modulo \(\ell\). The mass with \(v_\ell(f(t))=m\ge1\) at a given root is \((1-\ell^{-1})\ell^{-m}\), and odd \(m\) gives ramification. The unit part in each positive even-valuation stratum has mean quadratic character zero because \(f\) maps that root tube bijectively and measure-preservingly to \(\ell\mathbb Z_\ell\). At valuation zero the sign expectation, with ramified states given value zero, is
\[
 \frac1\ell\sum_{u\bmod\ell}\left(\frac{f(u)}{\ell}\right)
 =-\frac a\ell.
\]
Consequently the exact mean local factor is
\[
 B_{1,\ell}(s)
 = \rho_\ell+(1-\rho_\ell)\frac{1+x^2}{Q}
     -\frac{a}{\ell}\frac{\lambda x}{Q}.
 \tag{1}
\]

Let \(A_T(s)\) be the equal-weight average of \(L(E_{dD_t},s)\) over \(d<t\le T\) in the chosen arithmetic progression, with multiplicities when two parameters give the same twist. The limits of any finite collection of local factors are independent by the Chinese remainder theorem. To justify this for (1), discard the residue classes \(f(t)\equiv0\bmod\ell^j\), whose limiting density is \(3\ell^{-j}\). Off those classes the local squareclass is a function of \(t\bmod\ell^j\). The factors are bounded on compact sets in \(\Re s>3/2\), allowing \(j\to\infty\). In the same half-plane the Euler product tails tend uniformly to 1 on compact sets, uniformly in \(t\), by Hasse and the summability of \(\sum_\ell\ell^{1/2-\Re s}\). Thus
\[
 A_T(s)\ \longrightarrow\
 B_1(s)=\prod_{\ell\in S}L_\ell(E,s)\prod_{\ell\notin S}B_{1,\ell}(s)
 \tag{2}
\]
locally uniformly there.

For \(\sigma=\Re s>3/4\) on compact sets, the expansion of (1) is
\[
 B_{1,\ell}(s)=1-\lambda^2\ell^{-s}
       +(\lambda^2-1)\ell^{\,1-2s}
       +O\bigl(\ell^{-2\sigma}+\ell^{\,1-3\sigma}+\ell^{\,2-4\sigma}\bigr).
 \tag{3}
\]
The even part of the two reciprocal quadratics is \(1+(\lambda^2-1)x^2+O(|x|^4)\). Their odd part is \(\lambda x+O(|x|^3)\). The ramified mass changes the even part's quadratic term by \(O(\ell^{-1}|x|^2)\). These estimates give precisely the three summable errors displayed in (3).

Let \(Z(s)=\zeta^{S}(s)\) and let \(J(s)=L^{S}(\operatorname{Sym}^2 E,s)\) in unitary normalization, with the primes in \(S\) omitted. At a good prime, the linear terms of the local \(J\) and \(ZJ\) are \((\lambda^2-1)\ell^{-s}\) and \(\lambda^2\ell^{-s}\), respectively. Multiplying out (3) therefore gives the continuation
\[
 B_1(s)=\left(\prod_{\ell\in S}L_\ell(E,s)\right)
         H_1(s)\,\frac{J(2s-1)}{Z(s)J(s)}.
 \tag{4}
\]
Here \(H_1\) is the convergent product of the local remainders, holomorphic near \(1\). Each remainder is positive at \(1\), and the deviations from 1 are absolutely summable there, so \(H_1(1)>0\). The incomplete symmetric square function is regular and nonzero at \(1\). In the CM case one can use its factorization as the Gaussian quadratic character times the Hecke function of the square of the unitary angular character. Both are nontrivial unitary Hecke characters, with no zero at \(1\). The omitted factors are nonzero there. One can also read the order of (4) directly, since \(J(2s-1)\) and \(J(s)\) have the same meromorphic order at \(1\). Thus \(B_1\) has a simple zero at \(1\), with positive derivative.

Take a sufficiently small disk \(D_\varepsilon(1)\) where (4) is holomorphic. The sequence of finite averages \(A_T\) has no locally bounded subsequence on \(\{\Re s>1\}\cup D_\varepsilon(1)\) as \(T\to\infty\). Otherwise a subsequence would converge locally uniformly by Montel. Uniqueness from (2) would identify its holomorphic limit with (4), whereas \(A_T'(1)=0\) at each finite \(T\) and \(B_1'(1)>0\). Thus exact central zeros in a family of rational point twists can lose multiplicity under a limit established by local Euler factors.

## Higher-dimensional Kummer point counts

For a positive integer \(k\), take the quotient \(K_k=E^k/\{\pm1\}\) with the diagonal sign action and omit the image of \(E[2]^k\). The cover gives a quadratic twist over the function field of \(K_k\) with \(k\) tautological sections. As in the one-dimensional case, the sections up to torsion correspond to rational maps \(E^k\dashrightarrow E\) that are odd for the diagonal sign. Such a map extends to a morphism of abelian varieties followed by a translation, and oddness forces the translation to be two-torsion. The group of rational homomorphisms \(E^k\to E\) is freely generated by the projections since \(\operatorname{End}_{\mathbb Q}E=\mathbb Z\). Thus the generic rational rank is exactly \(k\). At a rational split point of the quotient represented by a tuple from \(E(\mathbb Q)^k\), the \(k\) sections specialize to that tuple. In particular for \(k=4\) the split fiber can be taken to have four independent specialized sections. [Quadratic twists parametrized by Kummer varieties](https://arxiv.org/abs/1404.3641)

For \(\ell\notin S\), each \(\mathbb F_\ell\)-point of the open quotient is a Frobenius-stable orbit of size two, with Frobenius acting either trivially or by sign. The respective counts are
\[
 \frac{(\ell+1-a)^k-4^k}{2},
 \qquad
 \frac{(\ell+1+a)^k-4^k}{2}.
 \tag{5}
\]
The first count uses \(E(\mathbb F_\ell)^k\), the second the points of the nonsplit unramified quadratic twist. Both subtract the same \(4^k\) fixed points before dividing by two. Uniform sampling from this finite open quotient gives a difference of probabilities
\[
 \beta_{k,\ell}=
 \frac{(\ell+1-a)^k-(\ell+1+a)^k}
      {(\ell+1-a)^k+(\ell+1+a)^k-2\cdot 4^k}
 =-\frac{k a}{\ell}+O_k(\ell^{-3/2}).
 \tag{6}
\]
For the estimate write \(b=a/(\ell+1)=O(\ell^{-1/2})\). The numerator divided by \((\ell+1)^k\) is \(-2kb+O_k(b^3)\), while the denominator so divided is \(2+O_k(b^2+\ell^{-k})\). Replacing \(\ell+1\) by \(\ell\) costs \(O_k(\ell^{-3/2})\). At inert primes \(a=0\), the split and nonsplit Euler factors agree.

These local means use only unramified states because the branch locus was omitted. They do not assume uniform distribution of rational points on the open quotient. Define
\[
 C_{k,\ell}(s)=\frac{1+x^2}{Q}+\beta_{k,\ell}\frac{\lambda x}{Q}
 \qquad(\ell\notin S).
\]
The expansion (3) for this factor has \(-k\lambda^2\ell^{-s}\) in place of \(-\lambda^2\ell^{-s}\). In addition to the errors in (3), there is \(O_k(\ell^{-3/2}|x|)=O_k(\ell^{-1-\sigma})\) from (6), also summable. It follows that
\[
 C_k(s)=\prod_{\ell\in S}L_\ell(E,s)\prod_{\ell\notin S}C_{k,\ell}(s)
    =\left(\prod_{\ell\in S}L_\ell(E,s)\right)
       H_k(s)\,\frac{J(2s-1)}{Z(s)^k J(s)^k},
 \tag{7}
\]
with \(H_k\) holomorphic near \(1\) and \(H_k(1)>0\). As \(J(1)\ne0\) and \(Z\) has a simple pole, \(C_k\) has order exactly \(k\) at \(1\). In this calculation the coefficient \(k\) comes from the odd binomial term of the finite field counts, and the simple pole contributed by each \(Z\) comes from the Rankin–Selberg factors. It is independent of the actual complex analytic rank of \(E\).

## Conditioning on split fibers

Now take the split rather than the averaged local factor at all primes \(\ell\le B\) outside \(S\). Use the Euler product continuation
\[
 C_{k,B}(s)=C_k(s)
   \prod_{\substack{\ell\le B\\\ell\notin S}}
             \frac{L_\ell(E,s)}{C_{k,\ell}(s)} .
 \tag{8}
\]
Each function still has order \(k\) at \(1\). There is a disk about \(1\), independent of \(B\) for fixed \(k\), where all the denominators in the finite product are nonzero. This follows from positivity at \(1\) for each prime and uniform closeness to 1 for large \(\ell\) by (6). On \(\Re s>1\), the denominators are nonzero as well, since \(C_{k,\ell}(s)=(1+x^2+\beta_{k,\ell}\lambda x)/Q\) and \(|\beta_{k,\ell}\lambda|\le2\) places the numerator roots on the unit circle in \(x\). Thus (8) is holomorphic on \(\{\Re s>1\}\) together with the disk. On \(\Re s>3/2\), it converges locally uniformly to \(L(E,s)\) as \(B\to\infty\) by uniform control of the Euler product tails. Local boundedness along any subsequence on the larger connected domain would then give \(L(E,s)\) as a holomorphic limit by Montel and uniqueness. On a sufficiently small disk, \(C_{k,B}(s)/(s-1)^k\) is holomorphic and nonvanishing for every \(B\). By Cauchy's formula the normalized subsequence converges to \(L(E,s)/(s-1)^k\), and Hurwitz gives nonvanishing of this limit at \(1\). Thus local boundedness would force exact analytic order \(k\). For \(k=4\) this would establish weak BSD for \(E\).

For \(k\ge5\) no such locally bounded subsequence can exist, since its holomorphic limit would force the known nonzero fourth derivative to vanish. This excludes obtaining local boundedness solely from the local factor expansions, the exact order formula (7), and convergence on the right, since all those properties hold for every \(k\). The \(k=4\) split fiber comes with four independent rational specializations and the \(k=5\) split fiber cannot have five. An analytic estimate that can use this global distinction is still needed.

## The transition at distance \(1/\log B\) from the center

Write \(R=ZJ\) and \(R_B,J_B\) for the products of the corresponding factors at \(\ell\le B\) outside \(S\). Put \(P_B(s)=\prod_{\ell\in S\text{ or }\ell\le B}L_\ell(E,s)\). From (7) and (8) the quotient
\[
 \frac{C_{k,B}(s)}{P_B(s)}
  =H_{k,>B}(s)\frac{J(2s-1)}{J_B(2s-1)}
                 \left(\frac{R_B(s)}{R(s)}\right)^k
 \tag{9}
\]
is the contribution of the local averaging beyond \(B\). The remainder product \(H_{k,>B}\) tends uniformly to 1 near \(1\) because the local errors are summable. Uniformly on every compact set of \(z\in\mathbb C\), (9) at \(s=1+z/\log B\) has the limit
\[
 \boxed{\quad
 \lim_{B\to\infty}\frac{C_{k,B}(1+z/\log B)}{P_B(1+z/\log B)}
 =\left(z\exp\!\left(\gamma+\int_0^1\frac{e^{-zu}-1}{u}\,du\right)\right)^k .
 \quad}
 \tag{10}
\]
Here \(\gamma\) is Euler's constant. The factor on the right has order exactly \(k\) at \(z=0\), regardless of the analytic rank of the test curve.

To check (10), the CM prime number theorem gives \(\sum_{\ell\le X,\ \ell\notin S}(\lambda_\ell^2-1)\log\ell=O_E(Xe^{-c\sqrt{\log X}})\). This follows by adding the ordinary prime number theorem to the formula for \(\lambda_\ell^2-2\). Hence \(\sum_{\ell\notin S}(\lambda_\ell^2-1)/\ell\) converges, and the higher prime powers in \(\log J_\ell(1)\) converge absolutely. Abelian convergence of the Euler product from the right identifies \(J_B(1)\to J(1)\). The same convergence holds at \(1+2z/\log B\), uniformly on compact sets of \(z\). Indeed the tail of the convergent prime sum remains uniformly small after multiplication by \(e^{-2z\log\ell/\log B}\) for \(\ell\le B\), by partial summation and the bounded total variation of the multipliers there. The terms from each fixed prime converge individually, and the higher prime powers are uniformly dominated. Therefore \(J(2s-1)/J_B(2s-1)\to1\) on this scale. [CM prime number theorem used in the derivative calculation](bsd-smoothed-prime-derivatives.md#prime-squares-and-the-constant)

By Mertens' product theorem,
\[
 R_B(1)\sim e^\gamma \operatorname{Res}_{s=1}R(s)\log B.
\]
In \(\log(R_B(1+z/\log B)/R_B(1))\), the contributions from \(J_B\) tend to zero by the last argument. The contribution from prime powers of exponent at least two in \(Z\) also tends to zero by domination. Its remaining term is
\[
 \sum_{\substack{\ell\le B\\\ell\notin S}}
       \frac{e^{-z\log\ell/\log B}-1}{\ell}
 \ \longrightarrow\ \int_0^1\frac{e^{-zu}-1}{u}\,du.
\]
For this convergence write \(g_z(u)=(e^{-zu}-1)/u\) with its continuous value at \(0\). The measure \((\log B)^{-1}\sum_{\ell\le B}(\log\ell)/\ell\,\delta_{\log\ell/\log B}\) converges weakly to Lebesgue measure on \([0,1]\) by the prime number theorem and partial summation. The \(g_z\) are uniformly bounded and equicontinuous for \(z\) in a compact set, giving uniform convergence. Finally \(1/R(1+z/\log B)=z/(\operatorname{Res}_{s=1}R(s)\log B)+O_K((\log B)^{-2})\) for \(|z|\le K\). Combining these facts proves (10).

The known part of the central scaling is therefore entirely accounted for by (10). Comparing it to the actual \(L(E,s)\) at \(1+z/\log B\) still requires a bound on the truncated target Euler product \(P_B(s)\) or a different way to compare the continuation with the rational specializations. [Lean checks of the point and local factor identities](../CongruentTwistAverages.lean)
