# Ordinary measures at both 3-torsion samples

For $E:y^2=x^3-57715^2x$, let $P_+,P_-$ be the two orbits in the primitive $3$-torsion of the auxiliary CM elliptic curve $E_0$. The complex second-derivative test is the sum of the two spectral samples. At $13$ and $29$ these same two points have bounded translated measures. Their sum is controlled by the rank-four ordinary branch, and their difference by a tame rank-zero twist. Their quotient removes the elliptic period and has an explicit Galois character. [Complex two-point test](congruent-spectral-isogeny-57715.md#an-exact-reduction-to-two-3-torsion-points)

## Translated distributions and their tame trace

Work at $\mathfrak p=(\pi)$ with $p=13,29$, and take $\alpha=3-2i$ or $5-2i$, respectively. Put $\beta=\alpha^n$, $u=\psi((\alpha))$ and $M=4\cdot57715$. The algebraic rational function $A^+$ is the $i$-invariant projection of the logarithmic derivative of the signed divisor. It satisfies the degree-$p$ trace law with scalar $u$, which is a unit. In normalized unit-torus coordinates, for $P\in E_0[3]$ use the finite measures
\[
\mu_{P,n}(x)=u^{-n}A^+([\beta^{-1}]P+x/\beta),\qquad x\bmod\beta.
\]
Here $[\beta^{-1}]$ denotes the inverse of $[\beta]$ on the finite $3$-torsion group. The shift therefore changes with $n$. Summing over the lifts of a residue and applying the division trace gives exactly $\mu_{P,n}$ from $\mu_{P,n+1}$. These samples are integral at the ordinary embedding since their reductions have prime-to-$p$ part of order dividing $3$, disjoint from the nonzero prime-to-$p$ pole divisor supported at $M$-torsion. Thus they define bounded measures $\mu_P$ on the additive labels $\mathbb Z_p$. Define $F_P(s)=\int_{\mathbb Z_p^\times}\langle x\rangle^s d\mu_P(x)$ on the principal multiplicative branch. The same notation $F_P(\chi)$ denotes evaluation at a finite-order principal character. Because $A^+$ is invariant under the Gaussian units, both evaluations are constant on each of the two $3$-torsion orbits. [Exact CM trace for $A^+$](congruent-spectral-isogeny-57715.md#distribution-and-uniqueness-from-the-isogenies)

For tame division by $3$, the two finite descent operations commute. Explicitly,
\[
\sum_{[3]R=P}\mu_{R,n}(x)=\psi((3))\mu_{P,n}(3x).
\]
Indeed the arguments on the left are all preimages of $[\beta^{-1}]P+3x/\beta$. Multiplication by $3$ permutes the unit labels, so the sum of their Mellin transforms is $-3\langle3\rangle^{-s}F_P(s)$. Write $S_p=F_{P_+}+F_{P_-}$ and $D_p=F_{P_+}-F_{P_-}$. Removing $R=O$ from the trace over $P=O$ gives
\[
4S_p(s)=(-3\langle3\rangle^{-s}-1)F_O(s).
\]
At $s=-2t$ the principal-unit factor is $\langle9\rangle^t$, the ordinary substitution for the complex degree factor $9^t$. The unshifted $F_O$ has exact order four at each prime. It is the same measure on the principal multiplicative quotient as the earlier construction with ordinary step $\alpha^{96}$: on the cofinal subsequence $\psi((\alpha))^{96n}=\alpha^{96n}$, and projecting $A$ to $A^+$ does not change a test invariant under $\mu_4$. Thus $S_p$ has exact order four. [Central one-axis Katz order](congruent-log-norm-measures-57715.md#multiplicative-character-sums-and-the-central-katz-restriction)

## A period-free ratio and nonvanishing of the tame denominator

Let $E'=E^{(-3)}$, so $E'$ is the congruent-number curve for $173145$. The odd-case Tunnell formula gives $L(E',1)/L(E_1,1)=(128/2)^2/\sqrt{173145}$, using the signed shell count $128$ and the count $2$ for $E_1:y^2=x^3-x$. Since $L(E_1,1)=\Omega/4$ in the auxiliary real period convention, the complex finite-character identity at $3$ implies the exact algebraic samples
\[
A^+(P_+)=-1024\sqrt{173145},\qquad A^+(P_-)=+1024\sqrt{173145}.
\]
Here $V_0^+=-\Omega A^+/(2\pi)$ and the Gauss sum for the quadratic character at $3$ is $3$. [Tunnell's formula](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf) · [Real base-period normalization](congruent-cyclotomic-jet-57715.md#modular-symbols-and-their-normalization) · [Two-orbit Gauss calculation](congruent-spectral-isogeny-57715.md#an-exact-reduction-to-two-3-torsion-points)

At $s=0$ take the total mass $A^+(P)$ and subtract the mass of the zero class modulo $\alpha$. If $\varepsilon_p=1$ at $13$ and $-1$ at $29$, multiplication by $\alpha^{-1}$ preserves the two orbits when $\varepsilon_p=1$ and exchanges them when $\varepsilon_p=-1$, according to its norm modulo $3$. It follows that $F_{P_\pm}(0)=(1-\varepsilon_p u^{-1})A^+(P_\pm)$. The two Euler factors reduce to $12\pmod{13}$ and $27\pmod{29}$. The two radicals are units at both primes. Consequently $D_p$ has a unit constant term, even as an integral Iwasawa series, and evaluates to a unit at every finite character of the principal branch. [Lean residue certificates](../CongruentLogPeriods.lean)

Let $\chi$ be a nontrivial principal character of exact conductor $\beta=\alpha^n$, and $\eta((a))=\chi(a)$. The difference of the two orbit evaluations can be unfolded with the quadratic norm character modulo $3$. Represent $P=a/3$ and let $a_n\equiv\beta^{-1}a\pmod3$. The combined residue $\delta=\beta a_n+3x\pmod{3\beta}$ has $\delta\equiv a\pmod3$ and $\delta\equiv3x\pmod\beta$. The product character $(\frac{\mathrm N\delta}{3})\chi(\delta)$ is therefore the one arising from the tame quadratic twist and the wild character together, with factor $\chi(3)^{-1}$. Apply the direct shifted-lattice interpolation at $3\beta$ and divide by $u^n$. The extra Hecke factor is $\psi((3))=-3$, and the quadratic character takes value $1$ on $M$, whose norm is a square modulo $3$. This gives
\[
\begin{aligned}
 F_O(\chi)&=\frac{2M}{\Omega}\chi(M)^{-1}L(\bar\psi\eta,1),\\
 4D_p(\chi)&=-\frac{6M}{\Omega}\chi(3M)^{-1}L(\overline{\psi'}\eta,1),
\end{aligned}
\]
where $\psi'$ is the character of $E'$. The factor four in the second equality is the orbit size. The interpolation argument for the direct formula uses only that $3\beta$ is prime to $M$. In particular all the displayed tame-twist denominator values are nonzero, by the unit constant of $D_p$. [Direct shifted-lattice formula](congruent-spectral-isogeny-57715.md#finite-twists-on-both-cm-axes)

The analytic ratio
\[
J_p(s)=\frac{3}{3+\langle3\rangle^s}\frac{S_p(s)}{D_p(s)}
\]
has exact order four. In the Iwasawa variable the factor $3+\langle3\rangle^s$ is a group element plus three and is a unit since its augmentation is four. For a nontrivial principal character $\chi$, replacing $\langle3\rangle^s$ by $\chi(3)$ gives the period-free interpolation
\[
J_p(\chi)=\frac{L(\bar\psi\eta,1)}{L(\overline{\psi'}\eta,1)}.
\]
Indeed $4S_p(\chi)=(-3\chi(3)^{-1}-1)F_O(\chi)$, so all period factors cancel. On the complex side the corresponding period-free ratio, formed from the sum and difference of the two actual spectral samples, is
\[
J_\infty(t)=\frac3{3\cdot9^t+1}\frac{V_t^+(P_+)+V_t^+(P_-)}{V_t^+(P_+)-V_t^+(P_-)}
=\frac{L(E,1-t)}{L(E',1-t)}.
\]
Thus $J_\infty''(0)=L''(E,1)/L(E',1)$ is the specific remaining coefficient. The equality of interpolation values above concerns complex finite-order twists and does not give this complex spectral derivative.

## Galois descent of the ratios

The residue of $A^+\omega$ at the pole indexed by $r$ is $\overline{\epsilon(r)}\chi_d(\mathrm Nr)/2$. For $\sigma\in\operatorname{Gal}(\overline{\mathbb Q}/K)$, the action on $M$-torsion is multiplication by a unit $g_M(\sigma)$ modulo $M$. Therefore $\sigma(A^+)$ is $A^+$ times the scalar $\xi(\sigma)=(\overline{\epsilon(g_M(\sigma))}\chi_d(\mathrm Ng_M(\sigma)))^{-1}$. Comparing residues gives the identity up to a holomorphic differential. Both normalized functions vanish at $O$, which removes that differential. The action at label level $\beta$ is multiplication by a unit $g_\beta(\sigma)$, and its action on the two tame orbits is the sign $\chi_3(\mathrm Ng_3(\sigma))$. For $\sigma$ fixing the values of $\chi$, the two ordinary evaluations $S_p(\chi)$ and $D_p(\chi)$ transform by the same factor $\xi(\sigma)\chi(g_\beta(\sigma))^{-1}$, with the additional tame sign on $D_p(\chi)$. This tame sign is the action on $\sqrt{-3}$ by the Weil pairing and the determinant of multiplication by $g_3$. Because $i\in K$, it follows that the algebraic number $J_p(\chi)/\sqrt3$ lies in $K(\chi)$. [Weil pairing and cyclotomic determinant](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=116)

The local Frobenius identity also holds in the Iwasawa variable $T$. At the chosen ordinary embedding its action on the finite ordinary labels is multiplication by the local unit eigenvalue $b$ of Frobenius on $E_0$'s étale Tate module. Frobenius changes the tame orbit by $\varepsilon_p$, so changing variables in the two measures gives the common group-like factor $\xi(1+T)^{-\log_p\langle b\rangle/\log_p(1+p)}$ for $S_p$ and $D_p$, and the additional sign $\varepsilon_p$ for $D_p$. The common factor cancels, and $\sqrt3$ has the same Frobenius sign $\varepsilon_p$ by the quadratic character of $3$ at these primes. Thus $J_p/\sqrt3\in T^4\mathbb Z_p[[T]]$, of exact order four. In particular its evaluation at a character of exact order $p^m$ belongs to $(\zeta_{p^m}-1)^4\mathbb Z_p[\zeta_{p^m}]$. A comparison carrying its second-order vanishing to the period-free complex ratio remains to be proved.

## What can be recovered by complex limits of the same characters

Let $\mathfrak q_1,\ldots,\mathfrak q_k$ be distinct Gaussian prime ideals away from the ramified axis $\bar{\mathfrak p}$ and choose generators $a_i$. The numbers $\log_p\langle a_i\rangle/\log_p(1+p)$ on the ordinary labels have no nontrivial integer linear relation. A relation would make the corresponding product of the $a_i$ a root of unity in the local embedding, hence a root of unity as an algebraic number. Unique factorization of its ideal rules this out. Average the phases $(\chi(a_i))_{i=1}^k$ over characters of exact order $p^m$. For any nonzero vector of integer exponents this average is a normalized Ramanujan sum at a nonzero $p$-adic integer. It is zero once $m$ exceeds that integer's valuation by more than one, since the sum over primitive characters is the sum over all characters minus the sum from the preceding level. The phases therefore equidistribute on the full $k$-torus, by approximation with trigonometric polynomials. This holds also if an even or odd conductor exponent is prescribed.

In particular, for any real $\tau$ one can select a sequence of primitive wild characters $\chi_m$ with $\eta_\beta(\mathfrak q)\to(\mathrm N\mathfrak q)^{-i\tau}$ at every prime away from $\bar{\mathfrak p}$, by taking larger finite sets of primes and then increasing the conductor. Define $R_\beta(z)=L(\bar\psi\eta_\beta,z)/L(\overline{\psi'}\eta_\beta,z)$ and $R(z)=L(E,z)/L(E',z)$. On $\operatorname{Re}z>3/2$ the Euler products show locally uniform convergence of $R_\beta(z)$ to $r_{\bar{\mathfrak p}}(z+i\tau)R(z+i\tau)$. Here $r_{\mathfrak l}(z)=(1-\bar\psi(\mathfrak l)p^{-z})/(1-\overline{\psi'}(\mathfrak l)p^{-z})$ for either prime $\mathfrak l$ over $p$, recording the Euler factor omitted at the ramified prime. The local convergence follows by uniform absolute convergence and nonvanishing of the denominator Euler product there. The complementary-axis twists have the opposite limiting phase and omit instead the prime $\mathfrak p$.

The fixed-wild-conductor functional equations of the two ratios can be divided without a Gauss factor. If $\beta=\alpha^n$, the two projected functional equations give
\[
R_\beta(z)=\chi_3(p)^n\chi(3)^{-1}9^{z-1}R_{\bar\beta}(2-z),
\]
using the two formulas over $E$ itself, once for $\chi$ at $\beta$ and once for the product with the tame character at $3\beta$. In the second formula the Gauss sum is $3\chi_3(p)^n\chi(3)\tau_\beta(\chi)$ by the Chinese remainder theorem. The extra factors $\psi((3))=-3$ and $\chi_3(\mathrm N(1-i))=-1$ cancel the sign and the factor three. The opposite axis is defined with the inverse conjugated character as before. As $\chi(3)\to9^{-i\tau}$, on $\operatorname{Re}z<1/2$ the limit is consequently $\chi_3(p)^n r_{\mathfrak p}(2-z-i\tau)R(z+i\tau)$ for fixed conductor parity. At $13$ the ordinary Euler factors of the ratio agree and the sign is always $+1$, so the limits on both wings are the same meromorphic continuation of $R(z+i\tau)$. At $29$ the two limiting Euler factors differ, even allowing the conductor parity sign. In fact if $x=\bar\psi(\bar{\mathfrak p})p^{-(z+i\tau)}$, they are $(1-x)/(1+x)$ and $(1-1/(px))/(1+1/(px))$, since the two Frobenius roots have product $p$. Neither sign makes these two rational functions equal. Thus the $29$-adic family with fixed conductor parity cannot converge meromorphically on a connected complex domain meeting both wings, even though its tame denominator is nonzero at the center for every character in the sequence. At $13$ the equality of wing limits leaves open the existence and control of a complex limit through the central strip. [Complementary-axis functional equation and its exact factors](congruent-spectral-isogeny-57715.md#finite-twists-on-both-cm-axes)
