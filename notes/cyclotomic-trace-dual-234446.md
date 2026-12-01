# The trace dual and the real weights for 234446.a1

The exact fourth cyclotomic augmentation enlarges the lattice of weights that give integral normalized pairings. In the 11-adic and 13-adic towers, the enlargement leaves the shortest nonzero weight unchanged at every layer of depth at least two. Its Euclidean length is $\sqrt{2p^{n-1}}$. As a consequence, weights in this enlarged lattice with a fixed bounded denominator cannot approximate the real Mellin weights for the second derivative, even uniformly in the individual real embeddings. [Cyclotomic traces and their relation to the derivative](cyclotomic-additive-traces-234446.md)

## The normalized trace dual

Let $p$ be 11 or 13, $n\ge2$, and $q=p^{n+1}$. Identify $K_n\otimes_{\mathbb Q}\mathbb R$ with its $p^n$ real embedding coordinates, using the usual Euclidean inner product. Let $V_n$ be the subspace of vectors whose coordinate sums in each fiber over a real embedding of $K_{n-1}$ are zero. Write $P_n=\mathcal O_{K_n}\cap V_n$. The additive periods $e_j=\gamma^j\eta_n$, with $j\in\mathbb Z/p^n$, generate $P_n$, as established by the trace-discriminant computation. They have one relation $\sum e_j=0$ in each block of lifts of a fixed $j'$ modulo $p^{n-1}$. Their Gram form on representatives is
\[
\langle e_i,e_j\rangle=q\,\mathbf1_{i=j}-p^n\,\mathbf1_{i\equiv j\bmod p^{n-1}}.
\]
Define $P_{4,n}=(\gamma-1)^4P_n$ and
\[
D_{a,n}=\{y\in V_n:\langle x,y\rangle/p^n\in\mathbb Z\text{ for all }x\in P_{a,n}\},\quad a\in\{0,4\},\qquad P_{0,n}=P_n.
\]
The modular-symbol trace $\mathcal A_n$ lies in $P_{4,n}$. Indeed $P_n$ is the cyclic module $\mathbb Z[Y]/\Phi_{p^n}(Y)$, where the index of multiplication by $(Y-1)^4$ is exactly $p^4$. Its containment at $p$ was proved from the ordinary series. The finite quotient has only $p$-power order, so this local containment implies integral containment. Thus for $y\in D_{4,n}$ the normalized pairing $\langle\mathcal A_n,y\rangle/\varphi(q)$ is in $(p-1)^{-1}\mathbb Z$.

For $z\in D_{0,n}$ put $k_j=\langle e_j,z\rangle/p^n$. Then $k_j$ are integers of sum zero in each block, and every such integer vector occurs. To see the metric, choose $p-1$ representatives from each block and denote its omitted one by $e_*$. The vectors $(e_i-e_*)/p$ are the normalized dual basis by the displayed Gram form. Equivalently the block Gram matrix divided by $p^n$ is $pI-\mathbf1\mathbf1^{\mathsf T}$ and its inverse is $(I+\mathbf1\mathbf1^{\mathsf T})/p$. This gives
\[
\|z\|_2^2=p^{n-1}\sum_{j\in\mathbb Z/p^n} k_j^2.
\]
The minimum over nonzero $z$ is $2p^{n-1}$, attained when one block has coordinates $1,-1,0,\ldots,0$ and the other blocks vanish. Any nonzero zero-sum integral block has at least two nonzero coordinates, each with square at least one. [Lean lower bound](../OrdinaryPacket234446.lean)

## The added weights from fourth augmentation

In the cyclic module $\mathbb Z[Y]/\Phi_{p^n}(Y)$, the element $p$ is a unit times $(Y-1)^{p^{n-1}(p-1)}$. One way to see this is to take the product of $1-\zeta_{p^n}^a$ over unit $a$. Each factor is associated to $1-\zeta_{p^n}$ since their integral ratio has norm one. The exponent exceeds four. Therefore $pP_n\subset P_{4,n}$ and $pD_{4,n}\subset D_{0,n}$.

For $y\in D_{4,n}$ use the integer coordinates $k_j$ of $z=py$. The fourth augmentation condition is precisely
\[
\Delta^4 k_j=0\pmod p\quad\text{for every }j,
\qquad \Delta k_j=k_{j+1}-k_j.
\]
Indeed $(\gamma-1)^4e_j$ yields the fourth finite difference after pairing against $y$. The residues are consequently a polynomial of degree at most three in $j\bmod p$, by the Newton difference formula over $\mathbb F_p$ in which $1!,2!,3!$ are units. If $y\notin D_{0,n}$ this polynomial is nonzero, since $k_j\equiv0$ for all $j$ would give all the normalized pairings of $y$ integral.

Every block of $p$ lifts has constant residue $c$ among the $k_j$, because $n\ge2$. If $1\le c\le p-1$, write the lift values as $c+pt_i$ with $\sum_i t_i=-c$. Then
\[
\sum_i(c+pt_i)^2=-pc^2+p^2\sum_i t_i^2\ge pc(p-c)\ge p(p-1).
\]
The first inequality uses $t_i^2\ge-t_i$ for integers. Equality at the first lower bound is attainable with $c$ entries equal to $c-p$ and the rest equal to $c$. At least $p-3$ residues have nonzero value under the cubic, and each such residue accounts for $p^{n-2}$ blocks. In particular, whenever $y\notin D_{0,n}$,
\[
\|y\|_2^2=p^{n-3}\sum_j k_j^2\ge(p-3)(p-1)p^{2n-4}>2p^{n-1}.
\]
The last inequality holds for $n\ge2$ and both primes. Together with the attained value in $D_{0,n}$, this proves the exact minimum in $D_{4,n}$. [Lean inequality for the residue lifts](../OrdinaryPacket234446.lean)

## Consequence for the second derivative

For an embedding $\sigma$ define $W_n(\sigma)=\sum_{r\ge1,\,p\nmid r,\,\sigma_r=\sigma}w_p(r)$ with the exponentially decaying weights $w_p(r)$ in the additive trace formula. Let $W_n^\circ$ be its orthogonal projection to $V_n$, obtained by subtracting the block means in the embedding coordinates. Then $\langle\mathcal A_n,W_n^\circ\rangle/\varphi(q)$ tends to $\Lambda''(1)$.

The norms of $W_n^\circ$ are bounded and satisfy
\[
\|W_n^\circ\|_2^2\longrightarrow(1-1/p)\sum_{p\nmid r}|w_p(r)|^2>0.
\]
For fixed distinct positive $p$-units $r,s$, their embeddings eventually land in different fibers over $K_{n-1}$. Otherwise the ratio $r/s$ would be a Teichmüller root of unity in $\mathbb Z_p$ by taking the limit in the tower, whereas the only positive rational root of unity is 1. Thus on every fixed finite set of frequencies the projected coordinate vectors are eventually orthogonal with squared norm $1-1/p$. The exponentially decaying tail contributes arbitrarily little uniformly in $n$ by its $\ell^1$ norm. At least one weight is nonzero because $J_{p^jr}/J_r\le e^{-\alpha_0 r(p^j-1)}$ makes the combined terms with $j\ge1$ smaller than $J_r$ for sufficiently large $r$. The same argument at any fixed frequency $r$ gives $W_n^\circ(\sigma_r)\to(1-1/p)w_p(r)$, so the supremum norms also stay bounded away from zero. [Mellin and trace limit](cyclotomic-additive-traces-234446.md)

Suppose a test vector $Y_n$ has $d_nY_n\in D_{4,n}$ for positive integer denominators $d_n$. Every nonzero such vector satisfies $\|Y_n\|_2\ge\sqrt{2p^{n-1}}/d_n$. Thus bounded Euclidean approximants to the Mellin weights would require $d_n\gg p^{(n-1)/2}$. Also, if $d_n$ were bounded and $\|Y_n-W_n^\circ\|_\infty\to0$, then $\|Y_n\|_2/\sqrt{p^n}\to0$ by the bounded Euclidean norms of $W_n^\circ$. The same minimum would force $Y_n=0$ eventually, contradicting the supremum lower bound for $W_n^\circ$.

Cauchy–Schwarz and the sharper second-moment bound below give convergence of the pairing error to zero if $\|Y_n-W_n^\circ\|_2=o((\log q)^{-1/2})$. The exact dual minimum rules out this fixed-denominator discreteness argument using fourth augmentation alone.

## The full lattice generated by the packet

Put $P_{\mathcal A,n}=\mathbb Z[G_n]\mathcal A_n=\Theta_nP_n$, and let $D_{\mathcal A,n}$ be its dual with the same pairing divided by $p^n$. The adjoint of $\Theta_n$ on the embedding space is $\Theta_n^\iota$ with $\iota(\gamma)=\gamma^{-1}$, since the Galois action permutes the coordinates. Over $\mathbb C$, $V_n$ splits orthogonally into one-dimensional character spaces for the characters of $G_n$ of order $p^n$. These are precisely the characters trivial on the tame factor that are primitive modulo $q$. The ordinary series gives $\Theta_n(\chi)\ne0$ on every such character. It follows that
\[
D_{\mathcal A,n}=(\Theta_n^\iota)^{-1}D_{0,n},\qquad
|\det(\Theta_n^\iota|_{V_n})|=\prod_{\operatorname{ord}\chi=p^n}|\Theta_n(\chi)|.
\]
The singular values are the same individual absolute values up to permutation. [Exact local packet index and valuation](cyclotomic-additive-traces-234446.md)

Write $m=p^{n-1}(p-1)=\dim V_n$. Each block of the basis of $D_{0,n}$ has Gram matrix $p^{n-1}(I+\mathbf1\mathbf1^{\mathsf T})$ of size $p-1$, and the blocks are orthogonal. The factor $I+\mathbf1\mathbf1^{\mathsf T}$ has determinant $p$, so $\operatorname{covol}(D_{0,n})^{1/m}=p^{(n-1)/2+1/(2(p-1))}$. In the half-period normalization, Birch–Stevens gives $|\Theta_n(\chi)|=(2/\omega^+)\sqrt q\,|L(E,\chi,1)|$ up to relabeling $\chi$ by its inverse. Evenness gives the real modular symbol and the Gauss sum has magnitude $\sqrt q$. Hence
\[
\operatorname{covol}(D_{\mathcal A,n})^{1/m}
=\frac{\omega^+p^{-1+\frac1{2(p-1)}}}{2\big(\prod_{\operatorname{ord}\chi=p^n}|L(E,\chi,1)|\big)^{1/m}}.
\]
Also, applying $\Theta_n^\iota$ to a nonzero vector in $D_{\mathcal A,n}$ and using the minimum in $D_{0,n}$ gives
\[
\min_{0\ne y\in D_{\mathcal A,n}}\|y\|_2
\ge\frac{\omega^+}{\sqrt2\,p\,\max_{\operatorname{ord}\chi=p^n}|L(E,\chi,1)|}.
\]
The full normalized trace dual thus has volume governed by the geometric mean of primitive twisted central values. [Birch–Stevens interpolation, Remark 2.3(c)](https://dominikbullach.github.io/MazurTate.pdf)

## Distance from the full trace dual

For every fixed positive integer $D$, as $n\to\infty$ one has
\[
\inf_{\substack{1\le d\le D\\d\in\mathbb Z}}
\operatorname{dist}_2(W_n^\circ,d^{-1}D_{\mathcal A,n})
\gg_{E,p,D}(\log q)^{-1/2}.
\]
The argument tests the real vector against a difference of two genuine packet translates. This gives an obstruction at the full lattice and is independent of the value of $\Lambda''(1)$.

For a fixed positive integer $s$ prime to $p$, put
\[
H_n(s)=\frac{\langle\sigma_s\mathcal A_n,W_n^\circ\rangle}{\varphi(q)},\qquad
H(s)=\frac{2}{\omega^+}\sum_{p\nmid r} w_p(r)\frac{a_{sr}}{sr}.
\]
Then $H_n(s)\to H(s)$ by the fixed-frequency estimate at $sr$. That estimate applies up to $r=q^{1/16}/s$, and the remaining sum tends to zero by exponential weight decay and the uniform $O(\log q)$ bound on normalized conjugates. The same relation holds with $W_n$ in place of its projection because the translated packet is in $V_n$. In particular $H(1)=\Lambda''(1)$. [Frequency estimate and Mellin weights](cyclotomic-additive-traces-234446.md)

At a good prime $\ell\ne p$ the Hecke relation is $a_{\ell r}=a_\ell a_r-\ell a_{r/\ell}$, with $a_{r/\ell}=0$ when $\ell\nmid r$. Inserting this gives
\[
a_\ell H(1)-\ell H(\ell)
=\frac{2}{\omega^+}\sum_{\substack{\ell\mid r\\p\nmid r}} w_p(r)\frac{\ell a_{r/\ell}}{r}
=2\ell\sum_{m\ge1}a_m J_{\ell m}=:C_\ell.
\]
In the second equality write $r=\ell u$ and use the expression for $w_p(\ell u)$, then collect $m=p^j u$ by multiplicativity at $p$. For $x=e^{-\alpha_0\ell}\le1/16$, the defining integral gives $J_{\ell m}\le x^{m-1}J_\ell$. The coefficient bound $|a_m|\le d(m)\sqrt m\le m^2\le4^{m-1}$ gives $\sum_{m\ge2}|a_m| J_{\ell m}\le J_\ell/3$, so $C_\ell>0$ for all sufficiently large good primes. Moreover $C_\ell\to0$ since $J_\ell\le 2x/(\alpha_0\ell)^3$, obtained by replacing $(\log t)^2$ by $(t-1)^2$ in its defining integral.

Choose $\ell$ with $0<C_\ell<1/(2D(p-1))$ and fix it. The genuine lattice contains $B_{\ell,n}=a_\ell\mathcal A_n-\ell\sigma_\ell\mathcal A_n$. Its normalized pairing with $W_n^\circ$ tends to $C_\ell$. Its normalized pairing with any $Y\in d^{-1}D_{\mathcal A,n}$ is in $[d(p-1)]^{-1}\mathbb Z$. For $1\le d\le D$ every point of this mesh is at distance at least $C_\ell$ from $C_\ell$ because $C_\ell$ is inside the first half interval. Thus for all sufficiently large $n$,
\[
\frac{C_\ell}{2}\le
\frac{|\langle B_{\ell,n},W_n^\circ-Y\rangle|}{\varphi(q)}
\le (|a_\ell|+\ell)\frac{\|\mathcal A_n\|_2}{\varphi(q)}\|W_n^\circ-Y\|_2.
\]
The elementary mesh inequality is checked in Lean. [Lean check](../OrdinaryPacket234446.lean)

### Second moment in the distance bound

The trace Gram formula and finite Fourier inversion give
\[
\|\mathcal A_n\|_2^2=p\sum_{\operatorname{ord}\chi=p^n}|\Theta_n(\chi)|^2
=\frac{4pq}{(\omega^+)^2}\sum_{\operatorname{ord}\chi=p^n}|L(E,\chi,1)|^2.
\]
Indeed the trace Gram formula is $q$ times the squared norm of the packet coefficient vector after projecting away the vectors constant on the top fibers. With the unnormalized character transform one divides the squared Fourier norm by $p^n$.

For the upper bound, in the modular-symbol split at $y_0=y_1=1/(q\sqrt N)$ take the character sum at a primitive character. The direct terms give $\tau(\bar\chi)S_q(\chi)$ and the dual terms give $\chi(-N)\tau(\chi)S_q(\bar\chi)$, by the substitution $c\equiv-(aN)^{-1}\bmod q$, where
\[
S_q(\chi)=\sum_{m\ge1}\frac{a_m}{m}e^{-\alpha_0 m/q}\chi(m),\qquad \alpha_0=2\pi/\sqrt N.
\]
After dividing by $\tau(\bar\chi)$, Birch–Stevens gives $L(E,\chi,1)=S_q(\chi)+\epsilon_\chi S_q(\bar\chi)$ with $|\epsilon_\chi|=1$. The inequality $|z+w|^2\le2(|z|^2+|w|^2)$ and conjugation reduce the bound to $\sum_{\chi\bmod q}|S_q(\chi)|^2$. Set $b_m=(a_m/m)e^{-\alpha_0m/q}$. Orthogonality of all characters and Cauchy–Schwarz with weights $(1+k)^{-2}$ give
\[
\begin{aligned}
\sum_{\chi\bmod q}|S_q(\chi)|^2
&=\varphi(q)\sum_{u\in(\mathbb Z/q)^\times}\Big|\sum_{k\ge0}b_{u+kq}\Big|^2\\
&\ll \varphi(q)\sum_{m\ge1}(1+m/q)^2 e^{-2\alpha_0m/q}\frac{|a_m|^2}{m^2},
\end{aligned}
\]
using $1\le u\le q$ as representatives. Since $f$ is a weight-two cusp form, $y|f(x+iy)|$ is invariant in absolute value under $\Gamma_0(N)$ and is bounded on the upper half-plane by cusp decay and compactness away from the cusps. Parseval at $y=1/X$ gives $\sum_{m\le X}|a_m|^2\ll_E X^2$. Dyadic summation now bounds the sum on the right after $\varphi(q)$ by $O_E(\log q)$, with a bounded tail above $q$. Hence $\|\mathcal A_n\|_2/\varphi(q)\ll_{E,p}\sqrt{\log q}$ and the distance estimate follows. [The exact two-height modular-symbol formula](mazur-tate-additive-limit.md)

The obstruction concerns bounded denominators and Euclidean control of the weight error. The exact vanishing of the unshifted signed pairing remains unresolved.
