# Secant divisibility calculations

These are informal partial results concerning a proposed construction for the rational Hodge conjecture.

## Integral cycle divisibility excludes the calibrated rank-two source on very general bases

Let \(X=C\times B\), where \(C\) is elliptic and \((B,H)\) is a very general principally polarized abelian \(n\)-fold. Write \(h=x+qH\) for \(x\) the degree-one elliptic class and \(d=1/(2q)\), with \(q>0\) even. Suppose an integral algebraic \(K_0(X)\)-class \(F\) has cohomological character
\[
\operatorname{ch}(F)=2N e^{s h}\cos(\sqrt d\,h),\qquad N\in\mathbb Z_{>0}.
\]
For every odd prime \(p\) dividing \(q/2\) with \(2p\le n\), necessarily \(p\mid N\). In particular for \(n=12\) and \(q=24\), every such class has \(3\mid N\). This rules out rank two, including every determinant parity and every elliptic stability type. It applies also to differences of bundles and to perfect complexes with that same character. More generally it excludes rank two at every level \(q=6v^2\) in the Eisenstein squareclass on these very general split bases.

Assume \(p\nmid N\). Integration over the elliptic factor gives \(2Ns\in\mathbb Z\) by integrality of \(c_1(F)\). Pull back by the multiplication isogeny \([M]\) on all of \(X\), with \(M=2N\). Since \(M^2s\in\mathbb Z\), twisting by a line of first Chern class \(-M^2s h\) gives an integral \(K_0\)-class with character \(2N\cos(\sqrt{d'}\,h)\), where \(d'=M^4d\). Its negative relative Fourier–Mukai class \(V\) on \(\widehat C\times B\) is again integral in \(K_0\). Using \(x^2=0\), the elliptic transform \(1\mapsto-\widehat x,\ x\mapsto1\) gives
\[
\operatorname{ch}(V)=2N\widehat x\,\cos(\sqrt{d'}\,qH)+2N\sqrt{d'}\,\sin(\sqrt{d'}\,qH).
\]
In particular this is a virtual class of rank zero, and its higher Chern classes are integral algebraic classes without needing any expected-codimension assertion about its support.

Put \(a=2Nd'q=NM^4\) and \(b=d'q^2=M^4q/2\). From the relation between the Chern character and the logarithm of the total Chern class, the part of \(c_t(V)\) containing \(\widehat x\) is
\[
2N\,\widehat x\,t\,Q(Ht),\qquad
Q(z)=(1+bz^2)^{-1}\exp\!\left(\frac{a}{\sqrt b}\arctan(\sqrt b\,z)\right).
\]
The formula only uses formal series with rational coefficients. More explicitly the odd character terms without \(\widehat x\) give the arctangent in the exponent. The terms containing \(\widehat x\) give \(2N\widehat x t/(1+bH^2t^2)\) in the logarithm, and their square vanishes. Define \(P_j=j![z^j]Q(z)\). The differential identity \((1+bz^2)Q'=(a-2bz)Q\) gives
\[
P_0=1,\quad P_1=a,\quad
P_{j+1}=aP_j-bj(j+1)P_{j-1}.
\]
Consequently \(P_j\in\mathbb Z\) and \(P_j\equiv a^j\pmod p\). The integral Chow class \(p_{B*}c_{j+1}(V)\) has cohomology \(2N P_j\theta_j\) for \(\theta_j=H^j/j!\). At \(j=2p-1<n\), Engel and Schreieder's divisibility theorem requires \(p\mid2N P_j\). This is impossible because \(a\) and \(2N\) are units modulo \(p\). In the \(p=3\) application the necessary cycle divisibility also follows from the earlier result of Engel, de Gaay Fortman, and Schreieder and the degeneration of a very general principally polarized abelian variety to a product with a sixfold. [Engel and Schreieder, Theorem 1.1 and Corollary 1.2](https://arxiv.org/html/2606.31894v1#S1) · [Engel, de Gaay Fortman, and Schreieder, Theorem 1.2](https://arxiv.org/html/2512.04902v1#S1)

#### Specialization also excludes very general nonsplit sources of this polarization type

Fix \(N,d,s\) as above, with some \(p\) satisfying the obstruction and \(p\nmid N\). A very general polarized abelian \((n+1)\)-fold \((A,h)\) of type \((1,q,\ldots,q)\) cannot have an integral algebraic \(K_0\)-class with the same character \(2N e^{s h}\cos(\sqrt d\,h)\). To prove this, work on a connected fine level cover for the polarization type. It is irreducible over \(\mathbb C\) and has a universal abelian scheme. A sufficiently ample power of the relative line of class \(2h\), obtained by pulling the Poincaré line back along the polarization graph, gives the polarization for relative Quot schemes.

Every integral \(K_0\)-class on a smooth projective fiber is a difference of vector bundles. By taking sufficiently positive twists of both bundles, they are represented by pairs of quotients of finite sums of negative powers of the relative ample line. The countably many choices of ranks, twists, numbers of generators and Hilbert polynomials give products of projective relative Quot schemes. On the open locus of locally free quotients, their fiberwise characters are locally constant in the pulled-back rational cohomology local system. The prescribed expression is also a flat section because \(h\) is. Therefore its locus in that open is a union of connected components and admits countably many finite-type parameter spaces. Existence on a very general fiber would force one irreducible parameter component to dominate the polarization moduli. The same argument allows \(s\) to vary over its countably many rational possibilities.

Take the closure of that component inside the corresponding proper product of Quot schemes. It surjects onto the moduli base, so there is a point over the split polarized fiber \(C\times B\) with \(B\) very general of principal type. The degree-one class on \(C\) and \(qH\) on \(B\) give exactly the required polarization type. Take an integral algebraic curve in the closure through this point with general point in the original component, and normalize the curve. The pulled-back universal abelian scheme over the smooth curve is smooth. Each of the two universal quotients is flat over the curve, so derived restrictions to its fibers agree with the ordinary sheaf restrictions. On the total space the coherent quotients are perfect as it is regular. Their Chern characters on the fibers therefore form flat cohomology sections and keep the prescribed expression at the split fiber. The resulting difference is an integral algebraic \(K_0\)-class there, contradicting the calculation above. [Moduli of abelian varieties of fixed polarization type](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C8676ACD8A2CB8DE0E028D7644505B57/S2050508625100188a.pdf/div-class-title-noether-lefschetz-cycles-on-the-moduli-space-of-abelian-varieties-div.pdf#page=2) · [Relative Quot construction](https://stacks.math.columbia.edu/download/quot.pdf)

In particular a rank-two class at \(q=24\), \(d=1/48\) on a special base could not extend over an open neighborhood of polarized deformations of that type. Such a neighborhood contains very general fibers. This conclusion concerns the type \((1,24,\ldots,24)\) and the indicated two-atom character. It leaves other polarization types, special bases with deformation constrained to a proper sublocus, and source multiplicities divisible by three for further analysis. The integral cycle theorem is used here solely as a necessary constraint on the exact class of a proposed seed for the rational Hodge conjecture.

#### At the calibration, unequal atom weights cannot evade the obstruction

The same argument rules out all ranks prime to three at \(q=24\), even if the two conjugate atoms have unequal weights. More generally suppose \(p\) is an odd prime with \(m=v_p(q)>0\) odd and \(2p\le n\). For \(d=1/(2q)\) consider the rational character
\[
e^{s h}\left(r\cos(\sqrt d\,h)+\beta\frac{\sin(\sqrt d\,h)}{\sqrt d}\right),
\qquad r\in\mathbb Z_{>0},\quad s,\beta\in\mathbb Q.
\]
An integral algebraic \(K_0\)-class with this character on a very general split fiber requires \(p\mid r\). The specialization argument then makes the same conclusion on a very general nonsplit fiber of this polarization type. The case \(p=3\) applies throughout the scale family \(q=6v^2\).

In fact assume \(p\nmid r\) and set \(u=\beta/r\) and \(D=r(s+u)\in\mathbb Z\). The coefficient of the primitive class \(xH\) in \(c_2\) is
\[
q\frac{(r-1)D^2}{r}+rq(d+u^2).
\]
This follows by expanding degree four of the character, or by centering at the determinant slope \(s+u\), where \(\operatorname{ch}_2\) becomes \(-r(d+u^2)h^2/2\). Since \(r\) is a \(p\)-unit and \(dq=1/2\), integrality forces \(v_p(qu^2)\ge0\). Because \(m\) is odd, this valuation is strictly positive whenever \(u\ne0\). In particular \(v_p(u)>-m/2\).

Pull back by \([r]\) and twist by the line with class \(-r^2(s+u)h\), an actual line since \(r^2(s+u)=rD\). Write \(\alpha=\sqrt{-d}\), \(M=r\), \(d'=M^4d\), \(u'=M^2u\), and \(\lambda_\pm=M^2(\pm\alpha-u)\). The new character is \(\sum_\pm w_\pm e^{\lambda_\pm h}\), with \(w_\pm=r/2\pm\beta/(2\alpha)\). Work in \(\mathbb Q_p(\alpha)\), with \(v_p(p)=1\). The weights are integral there, since \(v_p(\beta/\alpha)>0\). The negative relative Fourier transform gives
\[
\sum_\pm w_\pm(\widehat x-\lambda_\pm)e^{\lambda_\pm qH}
\]
as its character. Set \(A_\pm=q\lambda_\pm\) and \(R_\pm=-w_\pm\lambda_\pm\). The coefficient of \(\theta_j=H^j/j!\) in the pushforward of its integral \(c_{j+1}\) is
\[
j![z^j]\prod_\pm(1+A_\pm z)^{R_\pm}
\left(\frac{w_+}{1+A_+z}+\frac{w_-}{1+A_-z}\right).
\]
This follows by taking the part containing \(\widehat x\) in the formal logarithm of the total Chern class. Each \(A_\pm\) has valuation \(m/2>0\), and \(R_\pm A_\pm\) is integral. The factorial-scaled coefficient of degree \(j\) in \((1+A z)^R\) is \(\prod_{k=0}^{j-1}(RA-kA)\), congruent to \((RA)^j\) modulo the maximal ideal of the valuation ring. Multiplication of factorial-scaled series uses integral binomial coefficients. The parenthetical geometric series reduces to the constant \(w_++w_-=r\) in that convention. The pushed Chern coefficient consequently reduces to
\[
r\,(R_+A_++R_-A_-)^j
=r\bigl(rq(d'+(u')^2)\bigr)^j .
\]
It is a unit, since \(q d'=M^4/2\) is a unit and \(q(u')^2\) has positive valuation. As the coefficient is an ordinary integer by primitivity of \(\theta_j\), this contradicts Engel–Schreieder at \(j=2p-1\). Thus adding the sine component to a nonzero-rank secant atom at this calibration cannot cure the prime-three obstruction. Rank zero and ranks divisible by three are not decided by this test.

#### Inverse Orlov transport tests deformations of the whole product class

At \(q=24\), consider a polarized thirteenfold \((X,h)\) of type \((1,24,\ldots,24)\) and the marked Weil family through \(Y=X\times\widehat X\) given by the Gaussian pair \(\exp(\pm\sqrt{-d}\,h)\). Suppose a central algebraic perfect class on \(Y\) has inverse Orlov character \(\alpha_1\boxtimes\alpha_2^\vee\), where \(\alpha_1\) is one of the unequal- or equal-weight characters above and both ranks \(r_1,r_2\) are prime to three. Such a class cannot extend as an ordinary perfect class over a full open germ of the marked polarized Weil family. This tests a hypothetical deformation of the whole target object, without assuming that its inverse transforms continue to factor as external products.

Indeed the marked family contains the products \(Y_t=X_t\times\widehat X_t\) for nearby polarized deformations \((X_t,h_t)\) of the source of the same type. The Gaussian pair and the compatible rational polarization are carried by the fixed marked \(h_t\), so these product periods lie in the marked Weil family. On the product subfamily take inverse Orlov transport. It is the relative Poincaré transform in the second factor followed by pushforward under the addition automorphism. Its cohomological transform is flat, and a flat family of target perfect classes would yield integral \(K_0\)-classes on \(X_t\times X_t\) with character \(\alpha_{1,t}\boxtimes\alpha_{2,t}^\vee\). Derived restriction along the first factor times the zero section of the second has character \(r_2\alpha_{1,t}\). Very general \(X_t\) occur in every open germ, so the previous divisibility would require \(3\mid r_1r_2\), a contradiction. This also rules out an integral perfect representative of the prescribed transported character at a very general member of the product subfamily, regardless of its construction. [Markman, polarized Weil structures from the Gaussian pair and Orlov equivalence](https://arxiv.org/html/2502.03415v2#S1.SS3) · [Relative form of the inverse transform](https://arxiv.org/html/2509.23403v2#S9)

There is a related test on a split product with a marked elliptic summand \(C\subset X\). Given the same inverse character, restrict the second factor to \(C\), then push to the first factor. This is an integral \(K_0\) operation and multiplies \(\alpha_1\) by the elliptic degree of \(\alpha_2^\vee|_C\), by Riemann–Roch on \(C\). A rank-zero sine companion of elliptic degree prime to three therefore also cannot give an integral inverse product class on a very general split base when \(3\nmid r_1\). The two tests concern the entire specified Chern character. A multiple divisible by three, or a different character with the same Weil component, can escape these obstructions.

Independent exact arithmetic computed the pushforward coefficients by Newton's recurrence directly from the transformed moments. For the calibrated rank-two cosine, the codimension-five coefficient after the multiplication-by-two centering step is \(156237824\), congruent to \(2\) modulo \(3\). The check also covered unequal weights, an example with \(v_3(q)=3\) and a fractional weight parameter, and an example at \(p=5\).


#### Rank six is the first remaining rank for an actual bundle at this calibration

On any source with \(h^{r+1}\ne0\), an actual rank-\(r\) bundle with the two-atom character above must have equal atom weights and even rank. To check this use the normalized shift by \(-sh\), which does not change \(c_{r+1}\) of a rank-\(r\) virtual class by the formal twisting formula. Write \(\alpha=\sqrt{-d}\). The shifted total Chern polynomial is the evaluation at \(z=ht\) of
\[
(1+\alpha z)^{(r+\beta/\alpha)/2}
(1-\alpha z)^{(r-\beta/\alpha)/2}.
\]
The factorial-scaled coefficient of degree \(r+1\) is a monic polynomial in \(\beta\) of degree \(r+1\), since the linear term of the formal Chern logarithm is \(\beta z\) and its higher terms are affine linear in \(\beta\). For each \(0\le k\le r\), the value \(\beta=(2k-r)\alpha\) makes the displayed product an ordinary polynomial of degree at most \(r\). Thus the coefficient is exactly
\[
(r+1)![z^{r+1}]\,(1+\alpha z)^{(r+\beta/\alpha)/2}
(1-\alpha z)^{(r-\beta/\alpha)/2}
=\prod_{k=0}^r\bigl(\beta-(2k-r)\alpha\bigr).
\]
For rational \(\beta\) and negative \(\alpha^2\), this can vanish only at \(\beta=0\) with \(r\) even. Combining this with the prime-three obstruction on very general sources of type \((1,24,\ldots,24)\) excludes every actual bundle of ranks one through five, and every rank below thirteen not divisible by six.

The prime-three test alone leaves a degree-three cover, which the prime-five calculation below excludes on very general sources. An elliptic degree-three cover \(\rho:C'\times B\to C\times B\) pulls \(x+24H\) back to \(3x'+24H=3(x'+8H)\). A rank-two bundle on the cover with centered parameter \(9/48=3/16\) against \(x'+8H\) would push forward to a rank-six bundle of the required cosine shape downstairs. This follows from finite-flat Riemann–Roch and \(\rho_*\rho^*=3\). In the relative Fourier calculation upstairs the scalars \(2d'q\) and \(d'q^2\) are \(3\) and \(12\), with \(q=8\) and \(d'=3/16\). The unit used in the prime-three obstruction is therefore absent on this proposed cover. Existence of the rank-two bundle on the cover and a deformation mechanism for its pushforward remain open.

### Prime-five divisibility rules out the degree-three cover on very general sources

The preceding degree-three proposal passes the prime-three test but fails a separate test at \(p=5\). For \(q=24\) and, in fact, every \(q=6v^2\), an exact integral algebraic class of the shape \(2N e^{sh}\cos(\sqrt d\,h)\) on a very general source of type \((1,q,\ldots,q)\) in dimension thirteen requires \(15\mid N\). Thus the first surviving equal-weight rank in this family is thirty. This is only a necessary condition at rank thirty. It also excludes a rank-two representative of the exact pulled-back character on any isogeny to these sources whose degree is not divisible by fifteen.

Keep the notation \(a=NM^4,\ b=M^4q/2\) from the zero-rank relative Fourier calculation above. There is a closed congruence for its factorial-scaled coefficients \(P_j\), valid even if \(b\) is a unit. For an odd prime \(p\) with \(p\nmid N\), work modulo \(p\). More generally let
\[
Q_\mu(z)=(1+bz^2)^{-\mu/2-1}
\exp\!\left(\frac{a}{\sqrt b}\arctan(\sqrt b\,z)\right),
\qquad P_j=j![z^j]Q_\mu(z).
\]
Here \(\mu=0\) for the centered cosine calculation. Its coefficients satisfy \(P_0=1,\ P_1=a\) and \(P_{j+1}=aP_j-bj(\mu+j+1)P_{j-1}\), so they can be reduced modulo \(p\) whenever \(a,b,\mu\) are \(p\)-integral. In the residue field one has
\[
P_p=a^p-a(-b)^{(p-1)/2},\qquad
P_{p+j}=P_pP_j\quad(j\ge0).
\]
If \(b=0\), the first identity follows directly from the recurrence. Otherwise set \(\gamma^2=-b\) in a finite field extension and write \(Q_\mu\) as
\[
(1+\gamma z)^{-\mu/2-1+a/(2\gamma)}
(1-\gamma z)^{-\mu/2-1-a/(2\gamma)}.
\]
The factorial-scaled \(p\)-th coefficient of \((1+A z)^R\) is \(A^p(R^p-R)\). The intermediate terms vanish modulo \(p\) in the factorial-scaled product because they have binomial factors \(\binom pi\). The difference of the two exponents is \(a/\gamma\). Summing the two endpoint coefficients consequently gives \(a^p-a\gamma^{p-1}\). The second identity follows from the recurrence because its coefficients repeat modulo \(p\) and the second term vanishes at \(j=p\).

For \(\mu=0\) the recurrence at \(j=p-1\) gives \(P_p=aP_{p-1}\). Thus, if \(a\) is a unit, then
\[
P_{2p-1}=a\bigl(a^{p-1}-(-b)^{(p-1)/2}\bigr)^2\pmod p .
\]
At \(p=5\) and \(q=6v^2\) the integer \(b=M^4q/2\) is either zero modulo five or satisfies that \(-b\) is a nonsquare modulo five. Indeed \(M=2N\) is a unit under the supposition \(5\nmid N\), and \(-3\) is a nonsquare. So \(P_9\) is nonzero modulo five, and the pushforward of \(c_{10}\) is an integral algebraic multiple \(2NP_9\) of \(\theta_9\), contrary to the divisibility theorem because \(9<12\). The earlier prime-three calculation adds \(3\mid N\). Specialization gives the same conclusion for very general nonsplit sources. A rank-two class on a finite isogeny with the exact pullback character, on the other hand, pushes to the class with \(N=\deg\rho\). This excludes the proposed degree-three cover regardless of its possible deformation behavior. [Engel and Schreieder, Theorem 1.1](https://arxiv.org/html/2606.31894v1#S1)

#### At \(q=24\), the prime-five test also sees unequal weights and rank zero

Consider the more general rational character \(e^{sh}(r\cos(\sqrt d\,h)+\beta\sin(\sqrt d\,h)/\sqrt d)\) at \(q=24\), where \(r\) is any integral rank, including zero. The necessary conditions at five are \(r,\beta\in5\mathbb Z_{(5)}\). The first three moments justify reducing the center. Write \(D=rs+\beta\in\mathbb Z\). The next two factorial-scaled moments are \(s(2D-rs)-rd\) and \(s^2(3D-2rs)-d(2rs+D)\). They are five-integral because the first three Chern classes are integral, their character denominators are prime to five, and \(h^j\) is primitive at five for \(j=1,2,3\) in the split source. If \(s\) has negative five-valuation, the second moment first forces \(rs\) to be five-integral. The second and third then give \(2D-rs\equiv3D-2rs\equiv0\pmod5\). Hence \(D,rs,\beta\) are all zero modulo five, and \(r\) is divisible by five as well. If either \(r\) or \(\beta\) is a unit, it follows that \(s\) is five-integral. A multiplication isogeny \([M]\) prime to five then clears its denominator and permits an actual line twist to remove the center. The parameters of the resulting character are \(d'=M^4d,\ \beta'=M^2\beta\). For the rest of the calculation rename \(\beta'\) as \(\beta\).

There are two complementary operations. The pushforward of \(c_{j+1}\) after the negative elliptic Fourier transform, or the pushforward of \(c_{j+1}\) of the class itself along the elliptic factor, has coefficient of \(\theta_j\) equal to
\[
T_j=uP_j-\nu jP_{j-1},
\qquad
\begin{array}{c|cccc}
&a&\mu&u&\nu\\ \hline
\text{after Fourier transform}&rd'q&\beta&r&\beta q\\
\text{direct pushforward}&\beta q&-r&\beta&-rd'q
\end{array}
\]
in the above convention, with \(b=d'q^2\). For the first row, the character after Fourier transform is \(\widehat x(r\cos+\beta\sin/\sqrt{d'})+r\sqrt{d'}\sin-\beta\cos\), with arguments \(\sqrt{d'}qH\). In the Chern polynomial the part containing \(\widehat x\) is \(\widehat x t(r-\beta qHt)Q_\beta(Ht)\). For the direct pushforward, the \(x\)-dependent part of the character comes from differentiating the original expression in \(h\), and the Chern polynomial has \(xt(\beta+rd'qHt)Q_{-r}(Ht)\). These formulas give the two rows without assuming a locally free representative.

Choose the row for which \(u\) is a five-unit, so also \(a\) is a unit. Both rows satisfy \(a\nu=b u\mu\). The recurrence at \(j=p-1\) then gives \(P_p=(a/u)T_{p-1}\). Its periodic continuation gives
\[
T_{2p-1}=P_pT_{p-1}
=u\,a\bigl(a^{p-1}-(-b)^{(p-1)/2}\bigr)^2\pmod p .
\]
At \(p=5\), \(-b\) is a nonsquare and this coefficient is nonzero. The codimension-nine cycle divisibility gives a contradiction for either row. Therefore the test requires \(5\mid r,\beta\) in the five-local lattice even for a pure sine character of rank zero. For positive rank the earlier prime-three test still applies, giving \(15\mid r\) for arbitrary weights. The specialization argument extends these conditions to a very general nonsplit fiber of the prescribed type. Together with the rank cutoff, this rules out every positive actual rank below thirteen in this family at the calibration. The equal-weight conclusion \(30\mid r\) uses integral equal multiplicities. No claim is made about an unequal-weight class of rank fifteen.
