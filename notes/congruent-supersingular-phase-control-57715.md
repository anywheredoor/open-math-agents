# A supersingular control with the target functional-equation phase

Let $E=E_{57715}$ and $E_0=E_{145}$, with $E_d:y^2=x^3-d^2x$. For $E_0$ the Tunnell counts are 16 and 32, and the functional-equation sign is positive. The normalized second derivative lies in $[31.563,31.614]$ by directed Mellin evaluation, so this curve has complex order two. There is an explicit transformation of its primitive cyclotomic central values that has the exact functional-equation phase of $E$, the same two signed $3$-adic orders and leading residues as $E$, and all the corresponding primitive Mazur–Tate valuations. The transformed values still produce the unmodified complex order-two profile in the damped tests. [Directed Mellin calculation](../mellin_congruent_57715.py) · [Calculation output](congruent-supersingular-phase-control-145-mellin.log) · [Complex bound for the target](congruent-supersingular-abel-57715.md#an-explicit-bound-equivalent-to-the-rank-four-comparison)

## Signed orders and the phase adjustment

Use the same $3$-adic variable $1+T=[4]$ and Gaussian modular-symbol normalization for both curves. At $n=2$ the first reduced term of $\Theta_{0,n}$ is $2T^4$, and at $n=3$ it is $T^8$. Both primitive signs at these layers are positive, and the opposite-parity factors there start in degrees two and six. Thus both signed series for $E_0$ begin in degree two modulo 3, with leading coefficients 1 for $L^+$ and 2 for $L^-$. The two independent rational points $(-144,204),(-100,1050)$ give the exact lower bound of two on signed order by the CM main conjecture. Their Kummer classes $(-1,1),(-1,5)$ are independent modulo the torsion pairs $(-1,145),(145,290)$. Hence the signed series for $E_0$ are $T^2$ times units. [Exact bucket generator](../congruent_cyclotomic_jet.c) · [Signed interpolation and rank argument](congruent-supersingular-57715.md#signed-series-and-complex-twist-values)

Let $N_0=32\cdot145^2$, $N=32\cdot57715^2$, and set $b=145/57715=29/11543$. For a wild character write $u=\chi(b)$. Use the single multiplier
\[
 Q(u)=(1-u)^2.
\]
The modified element is $\Theta'_{n}=Q([b])\Theta_{0,n}$ in the finite group ring. The usual norm relation from $n$ to $n-1$ factors through the transfer from $n-2$ since $a_3=0$. It is preserved because multiplication by a group element commutes with transfer after projection. The two resulting signed series are precisely $Q L_{0}^\pm$.

$Q(u)=u^2Q(u^{-1})$. With $\Theta(\chi)=\tau(\chi)L(E,\bar\chi,1)/\Omega$, the positive-sign functional equation gives the phase $\Theta(\chi)=\bar\chi(N)\Theta(\bar\chi)$. On multiplying the corresponding $E_0$ identity by $Q$, the phase becomes $\chi(b)^2\bar\chi(N_0)=\bar\chi(N)$. This achieves the target phase for each primitive character. If a full completed functional equation is imposed as well, multiplying the completed twist of $E_0$ by $Q$ gives that same root number after changing the conductor normalization from $N_0$ to $N$. The corresponding uncompleted model includes the factor $(N_0/N)^{(s-1)/2}$, which is 1 at the center. [Twisted functional equation](https://link.springer.com/article/10.1007/s40993-023-00499-x#Sec2)

We have $b\equiv4\pmod9$. The coefficient of $T^2$ in $(1-[b])^2$ is therefore 1 modulo 3. The modified signed series have exact order four and start with $T^4$ and $2T^4$ modulo 3, respectively, in the common raw normalization. In particular their signed $\mu,\lambda$, their leading ratio, and the valuations
\[
 v_3(\Theta'_n(\chi))=\frac{4+q_n}{\varphi(3^n)}
\]
at every primitive character agree with those of $E$. The equality follows from the signed interpolation and the unit tails, and includes the first layers where the mod-3 Mazur–Tate polynomial need not detect a primitive value by itself. Lean verifies the original and transformed jets, the phase reflection on the full vectors at layers two and three, and the rational-point equations. [Lean certificate](../CongruentSupersingular57715.lean) · [Target valuations and parity factors](congruent-supersingular-57715.md#signed-series-and-complex-twist-values)

## The reweighting disappears from the complex damped test

The constant coefficient of $Q$ is one. The other shifts are $b,b^2$, whose reduced numerators are divisible by 29. Even in the damped average, which tests $m r/4^j$ for such a shift $r$, that factor of 29 persists. Fix one shift $r=A/B$ in lowest terms. The direct progression condition in the split Mellin calculation for $E_0$ is
\[
 B4^j \ell\equiv\pm A m\pmod{q/3}
\]
or its version modulo $q$. If the positive equality $B4^j\ell=A m$ holds, the direct term has $29\mid\ell$ and its coefficient is zero because $E_0$ is additive at 29. In every other case the first positive index is $\gg_{A,B} q/4^j$ provided $m<R$ and $j\le\lfloor (\log_3 q)/8\rfloor$. The rest of the direct progression is spaced by $q/3$ or $q$, and the dual Kloosterman bound is uniform in the unit test. Consequently every such shifted mean has error $O_{E_0,\epsilon,r}(q^{-1/4+\epsilon})$ uniformly in the stated range. The omitted geometric tail in $j$ is exponentially small by the uniform bound over all unit tests. These estimates apply to the undamped means by taking $j=0$ as well.

With $\rho,\delta,R$ as in the Abel calculation, the transformed test therefore has the same locally uniform profile as the original $E_0$ test,
\[
 \lim_{h\to\infty}\delta^2 A'_q(1+\delta z)=
 \frac{2L''(E_0,1)}{3\Omega_{E_0}}\frac{z^2}{(1+z\log4)^4},
\]
where $q=3^h$. This is nonzero for $z=1/8$. The signed orders and leading residues, the full primitive valuation sequence, the descent relation, and the exact functional-equation phase consequently permit the order-two growth excluded by the desired bound. The transformation preserves these specific data. It does not identify the transformed values with those of an elliptic curve of conductor $N$, nor does it give them the Mordell–Weil realization of $E$. A comparison using the authentic Hecke eigensystem or the rational points of $E$ remains open. [Uniform first-moment and damping estimates](congruent-supersingular-abel-57715.md#uniform-complex-estimate-near-the-center)
