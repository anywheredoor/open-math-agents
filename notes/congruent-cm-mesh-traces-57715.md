# Traces and heights of the CM mesh for \(E_{57715}\)

Let \(d=57715\), \(E=E_d\colon y^2=x^3-d^2x\), \(F=\mathbb Q(\sqrt{-2})\) and \(J=X_0(32)\) with origin the cusp at infinity. Write \(H_c\) for the ring class field of conductor \(c\) of \(F\). In this note \(P(s)\), for a positive reduced rational \(s=a/b\) with \((ab,2d)=1\), denotes the point called \(P(\log s)\) in the [CM point differences construction](congruent-cm-point-differences-57715.md). Set

\[
\tau_0=\sqrt{-2}/(8d),\qquad
\chi(v)=\left(\frac{v}{d}\right),\qquad
P(s)=\sum_{v\bmod d}[\chi(v)]\, [s\tau_0+v/d]_J,\qquad D(s)=4dab.
\]

The marked CM node \(x_v(s)=[s\tau_0+v/d]_J\) lies in \(J(H_{c_v(s)})\), where \(c_v(s)=D(s)/\gcd(d,a^2+32v^2b^2)\). The chosen complex logarithm of \(P(s)\) is \(i\sqrt d\,U(\log s)\), where \(U(\log s)=\sum_{n\ge1}(a_n(E)/n)e^{-n\alpha s}\) and \(\alpha=2\pi/\sqrt{32d^2}\). The seed \(P(1)\) is the identity, by the central value calculation in the linked construction.

## Hecke traces at auxiliary primes

Let \(\ell\nmid 2d\), and put \(e=v_\ell(ab)\). When \(\ell\mid a\) set \(\varepsilon=1\), and when \(\ell\mid b\) set \(\varepsilon=-1\). At \(e=0\) either sign is allowed. Set \(s_{\rm out}=\ell^\varepsilon s\), and for \(e>0\) set \(s_{\rm in}=\ell^{-\varepsilon}s\). Then

\[
\operatorname{Tr}_{H_{\ell D(s)}/H_{D(s)}}P(s_{\rm out})
=
\begin{cases}
[a_\ell(E)]P(s)-P(s_{\rm in})&e>0,\\
[a_\ell(E)]P(s)&e=0,\ \ell\text{ inert in }F,\\
[a_\ell(E)]P(s)-[\chi(\ell)](\sigma_{\mathfrak l}+\sigma_{\bar{\mathfrak l}})P(s)
    &e=0,\ \ell=\mathfrak l\bar{\mathfrak l}\text{ split in }F.
\end{cases}
\]

Here the two \(\sigma\)'s are the Artin actions of the primes above \(\ell\), and their sum is pointwise. The Frobenius convention can invert both actions without changing their sum.

At a node \(z=s\tau_0+v/d\), the Hecke correspondence gives the \(\ell+1\) arguments \(\ell z\) and \((z+t)/\ell\), \(0\le t<\ell\). These are the index-\(\ell\) sublattices of the source, with the transported level structure. At 2, after scaling each to an index-\(\ell\) sublattice, both lattices of the marked pair are unchanged. The sum of the arguments as points of \(J\) is \([a_\ell(E_1)][z]_J\). Indeed the Fourier primitive \(\sum_{n\ge1}a_n(E_1)e^{2\pi i n z}/n\) obeys this relation by the good-prime coefficient recurrence, with all terms tending to zero at infinity.

Increasing the numerator by a factor of \(\ell\) uses the argument \(\ell z\) and sends \(v\) to \(\ell v\bmod d\). Dividing \(s\) by \(\ell\) uses the unique \(t\) with \(v+dt\equiv0\bmod\ell\), sending \(v\) to \((v+dt)/\ell\bmod d\). Both reindexings preserve the factor \(\gcd(d,a^2+32v^2b^2)\), with \(a,b\) taken in lowest terms after the change. To check this modulo a prime of \(d\), multiplication of \(s\) by \(\ell\) either multiplies both terms by \(\ell^2\), or replaces \((a,b,v)\) with \((a,b/\ell,\ell v)\) and leaves the expression unchanged. Division is the inverse operation. Thus the pure outward node has local conductor exponent \(e+1\). For \(e>0\) the pure inward node has exponent \(e-1\). Either reindexing multiplies the weighted sum by the same sign \(\chi(\ell)\).

CM reciprocity identifies the relative orbit of the outward node with the descending index-\(\ell\) lattices. Here is the local check. At \(e=0\), the projective action on the lines in the reduction of the lattice is the action of \((\mathcal O_F/\ell)^\times\). In the inert case it is transitive on all \(\ell+1\) lines. In the split case the two coordinate lines are horizontal Hecke neighbors and diagonal multiplication is transitive on the other \(\ell-1\) lines. The horizontal lattices come from multiplying by the two fixed prime ideles, so one can take the same pair of Artin actions for all \(v\). For \(e>0\), take a local basis \(1,\ell^e\sqrt{-2}\) after rescaling the lattice. In this basis the order units act modulo \(\ell\) by projective lower unipotent matrices, with one fixed line and a regular orbit of size \(\ell\). The fixed line gives the ascending lattice with basis \(\ell,\ell^e\sqrt{-2}\). Changing this one local lattice scales neither entry of the marked pair at 2. The unit quotient is the relative Galois group by the ring class field description, since the global units are \(\{\pm1\}\). The relative degrees are \(\ell\) when \(e>0\) and \(\ell-\left(\frac{-2}{\ell}\right)\) when \(e=0\). [CM reciprocity on marked lattices](https://jmilne.org/math/xnotes/svi.pdf#page=106) · [Heegner point distribution relations](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/475417137355BE27B3888862CADB0286/S0010437X08003497a.pdf/global_divisibility_of_heegner_points_and_tamagawa_numbers.pdf)

For any positive \(c,c'\), one has \(H_c\cap H_{c'}=H_{\gcd(c,c')}\). Under reciprocity the intersection corresponds to the product of the two defining subgroups of the idele class group. At each prime the two local order unit groups are nested, so the product is the unit group of the order of conductor \(\gcd(c,c')\). In particular \(H_{\ell c_v(s)}\cap H_{D(s)}=H_{c_v(s)}\), and the degrees computed above show that the restriction from the uniform relative trace to the individual node's relative trace is bijective. Subtract the ascending or horizontal neighbors from the Hecke correspondence and sum with \(\chi(v)\). Dividing by the sign of the outgoing reindexing gives the displayed formula, using \(a_\ell(E)=\chi(\ell)a_\ell(E_1)\).

Induct on the number of prime factors of \(ab\), counted with multiplicity, and trace the formula further to \(H_{4d}\). The parent and, when present, its predecessor have zero trace by induction. Artin action commutes with trace in the split case because the ambient extension of \(F\) is abelian. The starting trace is \(P(1)=O\). Consequently

\[
\operatorname{Tr}_{H_{D(s)}/H_{4d}}P(s)=O
\]

for every permitted rational \(s\). Its trace from any containing ring class field also vanishes.

## A choice of mesh with orthogonal summands

Use \(k=100000\) and fix

\[
L=2d\cdot23\cdot31\cdot 2k(k-2)(k-1)(k+1)(k+2),\qquad A=kL.
\]

For \(q\equiv1\bmod L\), put \(h_q=\log(1+A/q)\), \(M_q=\lceil h_q^{-1}\log(16/(\alpha h_q))\rceil\) and \(s_q=(q+A)/q\). Define \(Q_q=\sum_{j=1}^{M_q}[j]P(s_q^j)\) and \(R_q=Q_{q+2L}-[2]Q_{q+L}+Q_q\). The three \(Q_{q+iL}\) lie in \(H_{4d m_i}\), where \(m_i=((q+iL)(q+(k+i)L))^{M_{q+iL}}\), and have zero trace to \(H_{4d}\).

The six factors \(q+iL,q+(k+i)L\), \(0\le i\le2\), are pairwise coprime. Each is \(1\bmod L\), and every prime factor of their nonzero pairwise differences divides \(L\). Hence the ring class fields of any two \(Q\)'s intersect in \(H_{4d}\). The two fields are Galois over \(H_{4d}\). In their compositum, the group fixing the first field restricts onto the full Galois group of the second. Average the Néron–Tate pairing using that group. The first point is fixed and the second sums to zero, so their pairing vanishes.

\[
\widehat h(R_q)=\widehat h(Q_{q+2L})+4\widehat h(Q_{q+L})+\widehat h(Q_q).
\]

There is also an upper bound \(\widehat h(R_q)=O(q^5(\log q)^6)\) for the fixed \(L\). A CM elliptic curve of conductor \(c\) is connected to a maximal-order curve over \(\overline{\mathbb Q}\) by a degree-\(c\) isogeny, using the inclusion of a proper invertible lattice into its maximal-order saturation. The isogeny inequality bounds its stable Faltings height above by \(O(1+\log c)\). Silverman's comparison with \(h(j)/12\), with error \(O(1+\log(1+h(j)))\), then gives \(h(j)=O(1+\log c)\). On \(J\) the degree-positive modular function \(j\) gives \(\widehat h(x_v(s))\ll 1+h(j(x_v(s)))\). This follows either by height comparison for ample divisors or by bounding the height of the \(x\)-coordinate as a root of an equation over \(\mathbb Q(j)\) of fixed degree. The finitely many fibers with degenerate specialized coefficients have bounded height. Thus at node \(j\) the height of \(P(s_q^j)\) is \(O(1+j\log q)\), by the triangle inequality for the square root of the canonical height. Another application gives \(\sqrt{\widehat h(Q_q)}=O(M_q^{5/2}\sqrt{\log q})\), and \(M_q=O(q\log q)\). [Comparison of Faltings and modular heights](https://econpapers.repec.org/bookchap/sprsprchp/978-1-4613-8655-1_5f10.htm) · [Isogeny and CM height formulas](https://link.springer.com/article/10.1007/s40993-017-0077-7)

## A non-torsion component at the last conductor step

Refine the progression by imposing \(q\equiv-A\bmod47\). This is possible since \(47\nmid L\), and \(k\equiv31\bmod47\). Then 47 divides the numerator of \(s_q\) and none of the other five factors. Use \(s=s_q^{M_q}\), \(D=D(s)\), and \(\ell=47\). For large \(q\), the exponent of 47 in \(D\) is at least two, and \(a_{47}(E)=0\) since \(47\equiv3\bmod4\). The Hecke trace law gives

\[
\operatorname{Tr}_{H_D/H_{D/47}}P(s)=-P(s/47^2).
\]

The point \(Z_q=[47]P(s)+P(s/47^2)\) therefore has zero relative trace. Its chosen logarithm is

\[
i\sqrt d\,\big(47U(\log s)+U(\log(s/47^2))\big).
\]

Here \(\alpha s\ge16/h_q\), and \(U(\log u)=e^{-\alpha u}+O(e^{-2\alpha u})\) as \(u\to\infty\), by \(a_1=1\) and \(|a_n(E)|\le2n\). Thus the imaginary logarithm is eventually positive and \(O(e^{-c q})\) for some \(c>0\).

The ring class fields used for the three \(Q\)'s have conductors prime to 23 and 31. Both rational primes are inert in \(F\), and \((r)\) for either one is principal with rational generator. Its Artin class is trivial in every ring class field in question. Every residue field there above \(r\) is therefore \(\mathbb F_{r^2}\), also in the class field of conductor the least common multiple of the three conductors. The rational elliptic curve \(J\) is isogenous to \(E_1\), so \(a_r(J)=0\) at both primes and the two residue group orders are \(576\) and \(1024\). Prime-to-\(r\) torsion injects under good reduction. Since 23 does not divide 1024 and 31 does not divide 576, every torsion point in these fields has order dividing \(\gcd(576,1024)=64\). For large \(q\), multiplying the logarithm of \(Z_q\) by 64 gives a positive imaginary magnitude below the lower bound \(L_1\) for any nonzero period from the point differences construction. This proves \(Z_q\) has infinite order.

If \(P(s)\) were fixed by \(\operatorname{Gal}(H_D/H_{D/47})\) after tensoring with \(\mathbb Q\), its relative trace there would equal \([47]P(s)\), and \(Z_q\) would be torsion. The other node terms of \(Q_q\) already lie in \(H_{D/47}\), so this argument gives more than non-torsion of \(Q_q\). In the compositum with the other two mesh fields, the last conductor step at 47 still has relative degree 47, and it fixes \(Q_{q+L},Q_{q+2L}\) and the earlier terms of \(Q_q\). The operator \(47-\operatorname{Tr}\) of that step therefore sends \(R_q\) to \([M_q]Z_q\). It follows that \(R_q\) is non-torsion for every sufficiently large \(q\) in the progression.

## Vanishing traces to each fixed ring class field

The construction also permits a single sequence whose traces to any fixed ring class field eventually vanish. At stage \(n\), take \(L_n\) divisible by \(L\), by all primes at most \(n\), and by all auxiliary mesh conductor factors from earlier stages. Use a prime \(\ell_n\equiv3\bmod4\) with \(\ell_n>\max(k+2,n)\) and \(\ell_n\nmid L_n\), and refine the progression for \(q\) by \(q\equiv-kL_n\bmod\ell_n\). Such primes exist by the infinitude of primes \(3\bmod4\). As before the marker divides just the numerator for the first mesh sum, and the proof with \(47\) replaced by \(\ell_n\) gives non-torsion for all sufficiently large \(q\) in that progression. In particular \(a_{\ell_n}(E)=0\). With \(L_n\) fixed at this stage, pick \(q_n\) large enough to have non-torsion and put the logarithm of \(R_{q_n}\) within \(1/n\) of \(i\sqrt d\,L''(E,1)/(2k^2)\). The limit is independent of \(L_n\) because \(A_n=kL_n\).

Write \(K_n=H_{4d m_{0,n}m_{1,n}m_{2,n}}\) for the ring class field containing the stage-\(n\) mesh, using its three pairwise coprime conductor factors. Its trace of \(R_{q_n}\) to \(H_{4d}\) is zero. For any fixed \(C\), all primes of \(C\) divide \(L_n\) eventually and then none divides any \(m_{i,n}\). With \(C'=\operatorname{lcm}(C,4d)\), the conductor intersection formula gives \(K_n\cap H_{C'}=H_{4d}\). Taking the trace from \(K_nH_{C'}\) to \(H_{C'}\) therefore uses exactly the same conjugates as tracing from \(K_n\) to \(H_{4d}\). A further trace to \(H_C\) yields

\[
\operatorname{Tr}_{K_nH_{C'}/H_C}R_{q_n}=O
\qquad\text{for all sufficiently large }n.
\]

The auxiliary conductor factors are also pairwise coprime across stages, so \(K_n\cap K_m=H_{4d}\) for \(n\ne m\). Thus the \(R_{q_n}\) themselves are pairwise orthogonal for the Néron–Tate pairing. In fact \(\langle R_{q_n},B\rangle=0\) eventually for every fixed \(B\in J(\overline{\mathbb Q})\). Choose a finite Galois field \(M/F\) over which \(B\) is defined. The intersection of \(M\) with the union of all ring class fields is contained in some \(H_C\), since that intersection is finite and the class fields form a directed union. Thus eventually \(K_n\cap M\subseteq H_{4d}\), by the conductor intersection just proved. The trace of \(R_{q_n}\) to \(K_n\cap M\) is zero by transitivity. In \(K_n M\), average the pairing over the group fixing \(M\) as in the orthogonality calculation.

## Consequence for the vanishing test

On this progression the limit of \(R_q\) is still the class of \(i\sqrt d\,L''(E,1)/(2k^2)\). A proof of convergence to the identity must handle non-torsion points. The explicit \(Z_q\) also shows that nonzero last-layer components can approach the identity exponentially at the chosen embedding.

For the control \(d=299\), use reduction primes 31 and 71 in the definition of \(L\) in place of 23 and 31. Both are inert in \(F\), and the residue group orders \(1024\) and \(5184\) again have gcd 64. The base trace identity, pairwise height orthogonality, non-torsion argument and eventual vanishing of all fixed-conductor traces apply unchanged. The directed enclosure \(31.30<L''(E_{299},1)<31.42\) proves the limit for that mesh is nonzero. The vanishing of the specified limit for \(d=57715\) remains open in this approach. [Control calculation](congruent-cm-point-differences-57715.md#a-control-with-both-trace-identities-and-a-nonzero-limit) · [Lean certificate for the finite-group and height-pairing arguments](../CMPointMeshTrace.lean)
