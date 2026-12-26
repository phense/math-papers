# The Lindelöf hypothesis via averaged prime sums

Peter Hense

2026-12-14

## Abstract

We give a criterion for the Lindelöf bound $|\zeta(1/2+it)|\ll_\varepsilon t^\varepsilon$ in terms of a prime sum averaged over a fixed finite set of dilations. One may prescribe the dilations and their convex weights in advance. If the bound fails, at least one zeta zero to the right of the critical line survives the averaging. Its contribution forces a prime excess on a family of intervals. OpenAI's comparison theorems over $\mathbb Q$ exclude this excess. We formalize the argument in Lean 4.

## 1. The critical line

Let $\zeta$ denote the meromorphic continuation of $\sum_{n\ge 1} n^{-s}$. We prove the growth bound proposed by Lindelöf [1].

**Theorem 1.** For every $\varepsilon>0$ there are $C>0$ and $t_0\ge 1$ such that
$$
|\zeta(1/2+it)|\le C t^\varepsilon \qquad (t\ge t_0).
$$

OpenAI [2, Theorem 1.1] proves that every nontrivial zero of a Dedekind zeta function lies on the critical line. Over $\mathbb Q$ this already implies Theorem 1 by Lemmas 2 and 3. We ask whether one can deduce the same bound by testing prime sums only against weights of a prescribed form.

Fix a prime $q\ge 10^6$. At scale $X>1$, for a prime $p$ and a dilation $s>0$ put
$$
w(p)=\frac{(p-1)\log p}{p^2},\qquad x_p(s)=\log(sp/X).
$$
For a nonnegative function $W$ and a cutoff $R>0$ consider
$$
\sum_{|x_p(s)|\le R}w(p)
  \frac{e^{\pi/4}W(x_p(s))+W(x_p(s)+\pi)}{e^{\pi/4}+1}.
$$
The second term evaluates $W$ at the dilation $e^\pi s$. Both terms use the same primes. Section 3 smooths an interval of length $\log q$ with a Gaussian. The pole at one contributes $\log q$. If Theorem 1 fails, Proposition 5 gives an excess of at least $2b/m$ above this value throughout a regular band $H$ of dilations, with $m=b^J$, $X=m^2b^{100}$ and $R=(\log b)/2$. Lemma 6 selects one band $K$ for all these dilations. For all sufficiently large powers $b$ of $q$, the comparison of OpenAI [2, 3] over $\mathbb Q$ rules out the resulting inequality
$$
 \sum_{p:sp/X\in K}w(p)\ge\log q+\frac{b}{m}\qquad(s\in H).
$$

Fix a finite family $D$ of real shifts $d_j$ with weights $\lambda_j\ge 0$ of sum one. Write
$$
W_D(x)=\sum_j\lambda_j W(x+d_j),\qquad
M_D(z)=\sum_j\lambda_j e^{-(z-1)d_j}.
$$
Replacing $s$ by $e^{d_j}s$ in a residue term gives
$$
\sum_j\lambda_j (X/(e^{d_j}s))^{z-1}
  =(X/s)^{z-1} M_D(z).
$$
In the first sum the shifts are $0,\pi$ and the weights are proportional to $e^{\pi/4},1$. Thus
$$
M_D(z)=\frac{e^{\pi/4}+e^{-\pi(z-1)}}{e^{\pi/4}+1}.
$$
This multiplier vanishes at $3/4+(2k+1)i$ for every integer $k$. A zero there would make no contribution, whatever its multiplicity.

In the proof of [2, Lemma 3.5] the Gaussian smoothing has nonzero transform at every $\rho-1$ arising from a nontrivial zero $\rho$. A single shift $d_1=0$ preserves this property since $M_D=1$. For a prescribed average we cannot start with an arbitrary zero. Proposition 4 shows that if the Lindelöf bound fails, then for each $D$ we can find a zero $\rho$ to the right of the critical line with $M_D(\rho)\ne 0$. The zero may depend on $D$.

## 2. A zero with nonzero multiplier

**Lemma 2.** Fix $1/2<\sigma<u<1$, $h>0$ and $\varepsilon>0$. For every sufficiently large $t$, if
$$
\zeta(z)\ne 0 \qquad (\mathrm{Re}(z)>\sigma,\quad |\mathrm{Im}(z)-t|\le h),
$$
then $\max_{u\le x\le 2}|\zeta(x+it)|\le t^\varepsilon$.

*Proof.* Write $c_t=2+it$. The polynomial growth bound on $0\le \mathrm{Re}(z)\le 4$ gives $|\zeta(z)|\le t^B$ on $|z-c_t|\le 2$ for some fixed $B>0$ and all large $t$. Absolute convergence gives $|\zeta(z)|\le 3$ on $|z-c_t|\le 1/2$, and the reciprocal series gives $|\zeta(c_t)|\ge 1/2$.

Choose $0<a\le 1$ with $a(1+\pi)\le 1/8$ and $a\pi\le h$. Put
$$
P(w)=c_t+a\log(1+w/2),\qquad r(x)=2(1-e^{(x-2)/a}).
$$
Use the principal logarithm. For $|w|<r(\sigma)<2$ the real part of $1+w/2$ exceeds $e^{(\sigma-2)/a}$. Thus $\mathrm{Re}(P(w))>\sigma$ and $|\mathrm{Im}(P(w))-t|\le h$. The image lies in $|z-c_t|<7/4$, since its horizontal displacement has modulus at most $3/2$ and its vertical displacement is at most $a\pi$. For $|w|<1/2$ we have $\bigl|\log |1+w/2|\bigr|\le 1$, so $|P(w)-c_t|<1/2$.

The function $f=\zeta\circ P$ has no zeros on $|w|<r(\sigma)$. Choose the analytic logarithm $F$ of $f(w)/f(0)$ with $F(0)=0$. Its real part is at most $\log 6$ on $|w|<1/2$ and at most $B\log t+\log 2$ on the full disk. Put $v=r(u)$ and $R=(v+r(\sigma))/2$, so $1\le v<R<r(\sigma)$. Borel–Carathéodory bounds $|F|$ by $O(1)$ on the circle of radius $1/4$ and by $O(\log t)$ on the circle of radius $R$. Hadamard's three-circles theorem gives
$$
\max_{|w|\le v}|F(w)|\ll (\log t)^\theta,\qquad
\theta=\frac{\log(4v)}{\log(4R)}<1.
$$
For $u\le x\le 2$, the point $w=2(e^{(x-2)/a}-1)$ has $|w|\le v$ and $P(w)=x+it$. Thus $\log|\zeta(x+it)|=O(1)+O((\log t)^\theta)=o(\log t)$ uniformly.

**Lemma 3.** Suppose that for each $1/2<u<1$, $a>0$ and $\varepsilon>0$, every sufficiently large $t$ admits a $y$ with $|y-t|\le a$ and
$$
\max_{u\le x\le 2}|\zeta(x+iy)|\le y^\varepsilon.
$$
Then Theorem 1 holds.

*Proof.* Fix $1/2<u<1$ and $\varepsilon>0$. Choose $l$ strictly between $1/2$ and $u$, and put $d=u-l$. With $B$ as in Lemma 2, take $D_0>0$ with $D_0d^2\ge B$ and $0<h\le 1/4$ with $D_0h^2\le\varepsilon/2$. Apply the hypothesis at $t-h/2$ and $t+h/2$ with left endpoint $l$, tolerance $h/2$ and exponent $\varepsilon/4$. We obtain heights $y_-\in[t-h,t]$ and $y_+\in[t,t+h]$. On the two horizontal sides of the rectangle $[l,2]+i[y_-,y_+]$ we have $|\zeta|\le t^{\varepsilon/2}$ for large $t$.

For $u\le x\le 3/2$, multiply $\zeta(z)$ by
$$
\exp\bigl(-D_0(\log t)(z-x-it)^2\bigr).
$$
The modulus of this factor is at most $t^{D_0h^2}$ on the horizontal sides and at most $t^{D_0(h^2-d^2)}$ on the vertical sides. The rectangle lies in $|z-c_t|<2$. The polynomial bound there and the maximum principle give $|\zeta(x+it)|\le t^\varepsilon$, since the factor equals one at the point of evaluation.

Fix $1<v<3/2$. Taking $u=2-v$ gives a bound of $t^{o(1)}$ on $|z-c_t|\le v$, since the heights there differ from $t$ by at most $v$ and absolute convergence covers $\mathrm{Re}(z)\ge 3/2$. Interpolate between radii $v$ and $7/4$ at radius $3/2$. The coefficient of $B$ in the resulting exponent is
$$
\frac{\log((3/2)/v)}{\log((7/4)/v)}\longrightarrow 0
\qquad (v\uparrow 3/2).
$$
Choosing $v$ first and then taking $t$ large gives the assertion at $1/2+it$.

**Proposition 4.** If Theorem 1 fails, then for every fixed $D$ there is a zero $\rho$ of $\zeta$ with $1/2<\mathrm{Re}(\rho)<1$ and $M_D(\rho)\ne 0$.

*Proof.* By Lemma 3 there are $u,a,\varepsilon$ in its stated ranges and $t_n\to\infty$ such that every $y$ with $|y-t_n|\le a$ violates the horizontal bound. Fix $1/2<\sigma<u$. After passage to a subsequence each $e^{-it_n d_j}$ converges to a number $\chi_j$ of modulus one. Locally uniformly in $z$,
$$
M_D(z+it_n)\longrightarrow F(z)=\sum_j\lambda_j\chi_j e^{-(z-1)d_j}.
$$
The identity $F(1-it_n)=\sum_j\lambda_j\chi_j e^{it_n d_j}\to 1$ rules out $F\equiv 0$. Thus $F$ has only finitely many zeros in $[\sigma,1]+i[-a,a]$. Choose $v\in(-a,a)$ distinct from their imaginary parts. For some fixed $h>0$ the modulus of $F$ has a positive minimum on $[\sigma,1]+i[v-h,v+h]$. Hence $M_D$ has no zeros on the translate of this rectangle by $it_n$ for large $n$.

Apply Lemma 2 at $t_n+v$. The horizontal bound fails there, so $\zeta$ has a zero in the indicated strip. Nonvanishing of $\zeta$ for $\mathrm{Re}(z)\ge 1$ away from its pole puts that zero in the translated rectangle.

## 3. Prime sums on intervals of dilations

With the weights of Section 1 and $\mathrm{Re}(z)>1$, the corresponding series satisfies
$$
\begin{aligned}
\mathcal P(z)&=\sum_p w(p)p^{1-z}\\
&=-\frac{\zeta'(z)}{\zeta(z)}
-\sum_p \frac{\log p}{p^{z+1}}
-\sum_p\sum_{j\ge 2}\frac{\log p}{p^{jz}}.
\end{aligned}
$$
For $\mathrm{Re}(z)\ge \sigma>1/2$ the sum over $j$ is bounded in modulus by $(\log p)p^{-2\sigma}/(1-2^{-\sigma})$. Both corrections converge locally uniformly for $\mathrm{Re}(z)>1/2$. The residue $r(z)$ of $\mathcal P$ is $1$ at $1$ and minus the multiplicity at a zero of $\zeta$. It is zero at all other points in the half-plane. There are no real poles in $(1/2,1)$, by the alternating series for $(1-2^{1-z})\zeta(z)$. These facts, nonvanishing on $\mathrm{Re}(z)=1$ away from the pole, and $0\le w(p)\le(\log p)/p$ give the hypotheses of the prime sum estimates in [3].

For a period $P>0$ call $W:\mathbb R\to[0,\infty)$ admissible if it is $1$-Lipschitz and $\sum_{k\in\mathbb Z} W(x+kP)\le 1$ for every $x$. Equivalently, the bound holds for every finite subsum. The average $W_D$ is admissible whenever $W$ is. Write
$$
S(W,T,u,R)=\sum_{|\log p-T+u|\le R}w(p)W(\log p-T+u).
$$

Fix an integer $q>1$ and put $P=\log q$. For integers $b\ge 2$ and $J\ge 1$ set
$$
m=b^J,\qquad X=m^2b^{100},\qquad T=\log X.
$$
A band is a finite family of nondegenerate closed intervals in $(0,\infty)$ with disjoint interiors. We also use the band to denote their union. An interval $[x,y]$ has logarithmic length $\log(y/x)$. For $\kappa>0$, a band $H$ is regular if it lies in $[1/b,b]$, contains between $\kappa\log m$ and $\kappa^{-1}\log m$ intervals in its given partition, and each has logarithmic length at least $\kappa$.

**Proposition 5.** Suppose Theorem 1 fails. Fix $D$ and $q$ as above. For every sufficiently large $J$ there is a $\kappa>0$ such that for every sufficiently large $b$ there are a regular band $H$ and one admissible $W$ satisfying
$$
S(W_D,T,\log s,(\log b)/2)\ge P+2b/m \qquad (s\in H). \tag{1}
$$

*Proof.* Take $\rho$ from Proposition 4. Set $\delta=50/(2J+100)$ and take $J$ large enough that $\delta<1/1000$ and $\mathrm{Re}(\rho)>1/2+10\delta$. We have
$$
\delta T=50\log b,\qquad \log m=(1/2-\delta)T.
$$

We give the finite contour argument of [3, `Gaussian.explicit`] for these weights. For $0<c\le\delta^2/10^{12}$ put
$$
G_V(x)=\frac{e^{-x^2/(2V)}}{\sqrt{2\pi V}},\qquad V=cT,\qquad
W(x)=\int_0^P G_V(x-y)dy.
$$
The translates of $[0,P]$ by multiples of $P$ partition the line up to endpoints, so the periodization of $W$ is one. Since $W'(x)=G_V(x)-G_V(x-P)$, the Lipschitz bound holds once $V\ge 1$.

Choose $1/2<\sigma_0<1/2+\delta$ and $Y>|\mathrm{Im}(\rho)|$ with $cY^2\ge 32$ so that no pole lies on the boundary of $[\sigma_0,2]+i[-Y,Y]$. This is possible by local finiteness. Besides $1$, the poles inside form a finite conjugation-invariant set $Z$ containing $\rho$. Write
$$
 A_z=\int_0^P e^{(z-1)y}dy,\qquad
 \Phi_z(u)=(z-1)(T-u)+\frac{cT}{2}(z-1)^2.
$$
Direct integration gives
$$
 A_1=P,\qquad A_z=\frac{q^{z-1}-1}{z-1}\quad(z\in Z).
$$
Since $|q^{z-1}|<1$ on $Z$, none of these coefficients vanishes. For all sufficiently large $T$, uniformly for $|u|\le\delta T$ and $R\ge\delta T/10000$, we claim
$$
 S(W,T,u,R)\ge P+\mathrm{Re}\sum_{z\in Z}r(z)A_z e^{\Phi_z(u)}
                 -e^{(-1/2+5\delta)T}. \tag{2}
$$

For $0\le y\le P$ set $\tau=T-u+y$. For real $x$ and $V>0$ the Gaussian integral gives
$$
 \frac{1}{2\pi i}\int_{1-i\infty}^{1+i\infty} e^{-vx+Vv^2/2}dv
 =\frac{e^{-x+V/2}}{\sqrt{2\pi V}}e^{-(x-V)^2/(2V)}=G_V(x).
$$
Indeed, put $v=1+it$ and take the Fourier transform of $e^{-Vt^2/2}$ at $x-V$. Substituting $x=\log p-\tau$ and $z=1+v$ gives
$$
\sum_p w(p)G_V(\log p-\tau)
=\frac{1}{2\pi i}\int_{2-i\infty}^{2+i\infty}
\mathcal P(z)e^{(z-1)\tau+V(z-1)^2/2}dz.
$$
We can interchange sum and integral because the sum of the absolute Dirichlet coefficients on this line is $\sum_p w(p)/p<\infty$ and the kernel decays as a Gaussian in the imaginary direction. Shift the segment between $2-iY$ and $2+iY$ to $\sigma_0$. On the left edge the logarithm of the kernel modulus is at most
$$
(-1/2+\delta)(1-\delta)T+cT/2\le(-1/2+3\delta)T.
$$
On the horizontal edges and the two omitted tails at real part two, the bound is $(-1/2+3\delta)T-(\mathrm{Im}(z))^2/2$. This follows from $\tau\le 3T/2$, $cY^2\ge 32$ and $cT\ge 2$. The series is bounded on the right line and its continuation is bounded on the three fixed edges. The total error is therefore $O(e^{(-1/2+3\delta)T})$.

The same estimate holds for truncation on the prime side. If $x=\log p$ and $|x-T+u|>R$, then $|x-\tau|\ge\delta T/20000$ for large $T$. The choice of $c$ gives $(x-\tau)^2\ge32cT^2$. Completing the square gives
$$
x-\frac{(x-\tau)^2}{2cT}\le \tau+cT-\frac{(x-\tau)^2}{4cT}\le -T.
$$
The discarded mass is at most $e^{-T}\sum_p w(p)/p$. Integrate over $0\le y\le P$. Each residue contributes $r(z)A_z e^{\Phi_z(u)}$, with main term $P$ from $z=1$. The factor $e^{2\delta T}$ absorbs the fixed error constants for large $T$, proving (2).

Use (2) at $u+d_j$ with $R=\delta T/200$. For large $T$ every $|d_j|\le R$, so for $0\le u\le\delta T/50$ the shifted arguments are allowed. Each truncated sum fits inside the common cutoff $2R$. Nonnegativity gives
$$
S(W_D,T,u,2R)\ge\sum_j\lambda_j S(W,T,u+d_j,R).
$$
For a zero $z\in Z$ of multiplicity $\nu_z$, averaging the residues gives
$$
\begin{aligned}
\sum_j\lambda_j r(z) A_z e^{\Phi_z(u+d_j)}
 &= r(z)A_z e^{\Phi_z(u)}\sum_j\lambda_j e^{-(z-1)d_j}\\
 &= C_z e^{\Phi_z(u)},\qquad
 C_z=-\nu_z\frac{q^{z-1}-1}{z-1}M_D(z).
\end{aligned}
$$
The weights sum to one, so the main term and error in (2) are unchanged. With $u=\log s$, the averaged inequality is
$$
\begin{aligned}
 S(W_D,T,\log s,2R)-\log q
 &\ge \mathrm{Re}\sum_{z\in Z}
 C_z (X/s)^{z-1} e^{cT(z-1)^2/2}\\
 &\qquad -e^{(-1/2+5\delta)T}.
\end{aligned}\tag{2a}
$$
Omit the terms with $C_z=0$. The remaining set contains $\rho$ and $C_{\bar z}=\overline{C_z}$.

For $v=u/T$ the real part of $\Phi_z(u)$ divided by $T$ is
$$
g_z(v)=(\mathrm{Re}(z)-1)(1-v)
+\frac c2\bigl((\mathrm{Re}(z)-1)^2-(\mathrm{Im}(z))^2\bigr).
$$
Since $\mathrm{Re}(\rho)>1/2+10\delta$, we can choose $c$ at the outset with $g_\rho(0)>-1/2+6\delta$. Two of these affine functions are identical only for equal or conjugate poles. Avoiding their finitely many isolated intersections, choose a closed interval $[\alpha,\beta]\subset(0,\delta/50)$ of positive length on which one conjugate pair leads by a fixed positive gap and its rate stays strictly above $-1/2+6\delta$.

Take $z=\sigma+i\gamma$ from this pair with $\gamma>0$. Its contribution together with that of $\bar z$ is
$$
\begin{aligned}
 2\mathrm{Re}(C_z e^{\Phi_z(u)})
 &=2|C_z|e^{Tg_z(u/T)}\cos(\psi_T-\gamma u),\\
 \psi_T&=\arg C_z+\gamma T(1+c(\sigma-1)).
\end{aligned}
$$
The cosine is at least $1/2$ when
$$
 \left|u-\frac{\psi_T+2\pi k}{\gamma}\right|
 \le \frac{\pi}{3\gamma}\qquad(k\in\mathbb Z).
$$
All other terms are exponentially smaller. Thus there are constants $L,\ell>0$ such that, for all large $T$, every block of length $L$ in $[\alpha T,\beta T]$ contains an interval of length $\ell$ on which
$$
\mathrm{Re}\sum_{z\in Z} C_z e^{\Phi_z(u)}\ge e^{(-1/2+6\delta)T}.
$$
This is the single-weight case of [3, `Selection.dominant_windows`]. Since $2R=(\log b)/2$ and
$$
e^{(-1/2+6\delta)T}-e^{(-1/2+5\delta)T}
=\frac{b^{250}-b^{200}}{m}\ge\frac{2b}{m},
$$
we have (1) at $s=e^u$ on each of these intervals.

Take $0<\kappa\le\min(1/2,\ell,(\beta-\alpha)/(2L))$. For large $b$, the integer $N=\lceil\kappa\log m\rceil$ is at most $2\kappa\log m$. Hence $NL\le(\beta-\alpha)T$. In each of $N$ consecutive blocks, exponentiate one interval of length $\ell$ on which the lower bound holds. Their union lies in $[1,b]$ because $\beta T<\log b$. This gives the required band with the same $W$ on every component.

**A criterion for one fixed average.** Fix $D$ and an integer $q>1$. Suppose that for arbitrarily large integers $J$ we have the following property. For each $\kappa>0$ there are arbitrarily large integers $b$ at which (1) fails for every band $H$ regular with parameter $\kappa$ and every admissible $W$. Then Theorem 1 holds.

Indeed, if the bound failed, we could choose such a $J$ large enough for Proposition 5. Take the $\kappa$ supplied by that proposition. The criterion excludes (1) for arbitrarily large $b$, whereas Proposition 5 gives (1) for every sufficiently large $b$.

## 4. One band for all dilations

**Lemma 6.** Fix integers $q>1$ and $J\ge 10^5$. There is an integer $b_0=b_0(q,J)$ with the following property. For each integer $b\ge b_0$, let $H\subseteq[1/b,b]$ be a band, $D$ a family as in Section 1 and $W$ admissible for period $\log q$. If (1) holds throughout $H$, there are bands $K\subseteq L\subseteq[1/b,b]$ such that
$$
\sum_{p: sp/X\in K}w(p)\ge \log q+b/m \qquad (s\in H). \tag{3}
$$
The band $L$ has at most $m^{100}$ intervals and total logarithmic length $P$. Every $x>0$ has $xq^j\in L$ for some integer $j$. The logarithmic length of $K$ is at least $P-m^{-3}$, and the closed interval of radius $m^{-100}$ about each point of $K$ lies in the interior of $L$.

*Proof.* We follow the degree-one case of OpenAI's rounding theorem [3, `round_statement`]. The argument uses $D$ and $W$ only through the admissible weight $W_D$. Write $A=\log b$ and $x_p=\log p-T$. For $|u|\le A$ a prime with $|x_p+u|\le A/2$ belongs to $[X/b^2,Xb^2]$. Restrict attention to these latter primes. There are at most $U=Xb^2$ of them, their logarithms are separated by at least $1/U$, and each has weight at most $M=b^3/X$ since $\log U\le b$ for large $b$.

Divide $[0,P]$ into $N=Xb^4$ cells with left endpoints $id$ for $0\le i<N$ and last right endpoint $P$. Set $\eta=m^{-32}$. Choose
$$
P/N-P/(2N^2)\le d\le P/N
$$
so that $|jd-(x_p-x_{p'})|>6\eta$ for all $1\le j<N$ and all sample pairs. The excluded intervals have total length at most $12NU^2\eta<P/(2N^2)$ for large $b$, since $N^3U^2\eta=b^{516}/m^{22}$. Each cell has length between $P/(2N)$ and $2P/N<1/U$. At any shift $u$, at most one sample $x_p+u$ can lie within $3\eta$ of a left endpoint in any one translated period. Two such samples would violate either the choice of $d$ or their separation.

Let $I_i=[id,t_i]$ be cell $i$, with $t_i=(i+1)d$ except for $t_{N-1}=P$. Write $\mathcal I$ for the integers $k$ with $[kP,(k+1)P]\subseteq[-A,A]$. Periodization lets us choose probabilities
$$
 \pi_{ik}=W_D(id+kP)+\mathbf 1_{k=0}
 \left(1-\sum_{h\in\mathcal I} W_D(id+hP)\right),\qquad k\in\mathcal I.
$$
For a choice $\mathbf k=(k_i)_{i<N}$ and trim $a$, define
$$
\begin{aligned}
 I_{ik}(a)&=[id+kP+a,t_i+kP-a],\\
 F_{ik}(u,a)&=\sum_{p: x_p+u\in I_{ik}(a)}w(p),\qquad
 F_{\mathbf k}(u,a)=\sum_{i<N} F_{i k_i}(u,a).
\end{aligned}
$$
The sums use only the sample primes. For $a>0$ the trimmed cells are disjoint. Let $\mathbf k'$ have independent coordinates with $\Pr(k'_i=k)=\pi_{ik}$. Then
$$
\begin{aligned}
 \mathbf E F_{\mathbf k'}(u,3\eta)
 &=\sum_{i<N}\sum_{k\in\mathcal I}\pi_{ik} F_{ik}(u,3\eta)\\
 &\ge S(W_D,T,u,A/2)-\frac{2A}{P}M-UM\frac{2P}{N}.
\end{aligned}
$$
Indeed, every sample in the inner window lies in an available period, since $A\ge4P$. Charge each lost sample to the nearby left endpoint, using the next period for a right endpoint at a period boundary. All charged endpoints belong to available periods because the sample lies in $[-A/2,A/2]$. At most one sample is charged per period, at cost at most $M$. Elsewhere the Lipschitz bound costs at most $2P/N$ per unit of weight. Substitution of $U,M,N$ bounds the loss by
$$
 \frac{2A}{P}M+UM\frac{2P}{N}
 =\frac{2A}{P m^2 b^{97}}+\frac{2P}{m^2b^{99}}\le\frac{b}{2m}
$$
for large $b$.

Take an $\eta$-net $Y$ of $[-A,A]$ with $|Y|\le 1+2A/\eta$. For $y\in Y$ let
$$
\begin{aligned}
 D_i(y)&=\sum_{h<i}\left(\sum_{k\in\mathcal I}\pi_{hk} F_{hk}(y,2\eta)
                         -F_{h k_h}(y,2\eta)\right),\\
 U_i&=\sum_{y\in Y}e^{mD_i(y)}.
\end{aligned}
$$
Each cell contains at most one sample, so $0\le F_{ik}\le M$. With the first $i$ choices fixed, $Z_y=m(D_{i+1}(y)-D_i(y))$ has mean zero under $\pi_{ik}$ and $|Z_y|\le mM\le1$. Since $e^x\le1+x+x^2$ for $|x|\le1$,
$$
 \mathbf E_i U_{i+1}=\sum_{y\in Y}e^{mD_i(y)}\mathbf E_i e^{Z_y}
 \le (1+(mM)^2)U_i.
$$
Now fix $k_i$ with $U_{i+1}$ at most this expectation. From $U_0=|Y|$ we obtain, simultaneously for all $y\in Y$,
$$
 m D_N(y)\le\log U_N\le\log(1+2A/\eta)+N(mM)^2
 =\log(1+2A/\eta)+b^{-90}\le b/2.
$$
Here $J$ is fixed, so $\log(1+2A/\eta)=O_J(\log b)$. For each $|u|\le A$ take $y\in Y$ with $|u-y|\le\eta$. The inclusions $I_{ik}(3\eta)+y-u\subseteq I_{ik}(2\eta)$ and $I_{ik}(2\eta)+u-y\subseteq I_{ik}(\eta)$ give
$$
\begin{aligned}
 F_{\mathbf k}(u,\eta)&\ge F_{\mathbf k}(y,2\eta)
 \ge \mathbf E F_{\mathbf k'}(y,2\eta)-b/(2m)\\
 &\ge \mathbf E F_{\mathbf k'}(u,3\eta)-b/(2m)
 \ge S(W_D,T,u,A/2)-b/m.
\end{aligned}\tag{3a}
$$
Set
$$
 L=\bigcup_{i<N}\exp I_{i k_i}(0),\qquad
 K=\bigcup_{i<N}\exp I_{i k_i}(\eta).
$$
The cells cover one period modulo $P$, so $L$ has the asserted covering property and length. For large $b$, $N\le m^{100}$, $2N\eta\le m^{-3}$ and $\eta/b>m^{-100}$. The last inequality supplies the buffer by the mean value theorem for the exponential. For $s\in H$ every prime with $sp/X\in K$ belongs to the sample, since $s,sp/X\in[1/b,b]$. At $u=\log s$, (3a) and (1) give
$$
 \sum_{p:sp/X\in K}\frac{(p-1)\log p}{p^2}
 =F_{\mathbf k}(\log s,\eta)
 \ge \log q+\frac{2b}{m}-\frac b m=\log q+\frac b m,
$$
which proves (3).

## 5. The arithmetic comparison

Fix a prime $q\ge 10^6$, an integer $J\ge 10^5$ and $\kappa>0$. A scale $\mathfrak s$ consists of $b,m=b^J$, a regular band $H$ and bands $L,K$ with the geometric properties in Lemma 6. We require $m$ to be a power of $q$. A statement holds at all sufficiently large scales if it holds for every allowed choice of the bands once $b$ exceeds a threshold. The threshold may depend on $q,J,\kappa$.

We specialize the comparisons of OpenAI [2, Theorems 5.5 and 5.6] to $\mathbb Q$. The integer scales, admissibility conditions and constants below follow the Lean proofs [3, `Activation.Theorem`] and [3, `Comparison.UnboundedGain`]. We cite the estimates for the auxiliary tensors and the construction of the digit circuits from [3].

**The gain.** A finite nonempty set $E$ indexes the labels. At each site $u$ in the plane a view $V$ records a partition of $E$. Only finitely many sites distinguish any labels. The centered view $V^{\mathrm{c}}$ gives the full label at the origin and agrees with $V$ elsewhere. Write $V^{\mathrm{c}}_u(e)$ for the class of $e$ at site $u$ in this view. The corresponding tensor over a field $k$ is
$$
 T_k(V)=\sum_{e\in E}\bigotimes_u \mathbf e_{V^{\mathrm{c}}_u(e)},
$$
where $\mathbf e_a$ is a basis vector and the product runs over the origin and the informative sites. Write $h_0(V),h_1(V)$ for the prices of this tensor over $\mathbb Q,\mathbb F_q$ under a pair $\Pi$ of homogeneous plane prices for the trivial absolute values, as defined in [3, `Price.Defs`]. Joining views records the tuple of their data at each site. Write $[x]_u$ for a copy of the signal $x$ at $u$.

Put $e_1=(1,0)$. For integer signals $x_i$ on $E$ indexed by a finite set $I$, positive depths $v_i$ and $r\ge1$ integer outputs $y_j$ on $E$, form
$$
 V^+=V\vee\bigvee_{i\in I}[x_i\bmod q]_{v_i e_1}
       \vee[(y_1,\ldots,y_r)]_{e_1/100}.
$$
The centered view $V^{\mathrm{c}}$ must hold $x_i$ throughout a convex polygon $D_i$ containing the origin, possibly degenerate. A site holds functions of its local data. Allow joint computation at a site. If two sites hold the same signal, every site on the segment between them holds it as well. With $\omega_\theta=(\cos\theta,\sin\theta)$ and $[t]_+=\max(t,0)$ put
$$
 h_{D_i}(\omega)=\max_{u\in D_i}u\cdot\omega,\qquad
 I_i(a)=\frac12\int_0^{2\pi}
 [a\cos\theta-h_{D_i}(\omega_\theta)]_+d\theta.
$$
The charge for copying the residues [3, `Comparison.LowSignal`] and the gain per output [3, `Comparison.Gain`] are
$$
 B_{\mathrm{low}}=(\log q)\sum_{i\in I} I_i(v_i),\qquad
 G=\frac{h_1(V^+)-h_0(V)-B_{\mathrm{low}}}{r}.
$$

**Admissibility.** Each $x_i$ has a bound $|x_i(e)|\le e^{H_i}$ with $H_i\ge0$ and a band $S_i$ of logarithmic length $\log q$ meeting every orbit $xq^{\mathbb Z}$ for $x>0$. Choose $s_i>0$ with $S_i\subseteq[s_i,\infty)$. For a size parameter $C\in\mathbb N$ the bounds are
$$
\begin{aligned}
 \sum_{i\in I}\frac{1+H_i}{s_i v_i}I_i(2v_i)&\le r m^2 b^{50},
 & |I|&\le r m^C,\\
 \max(v_i,s_i^{-1},\# S_i)&\le m^C,
 & |y_j(e)|&\le q^m e^{C\sqrt{\log m}}.
\end{aligned}
$$
Here $\# S_i$ counts the intervals in the given partition.

The trimmed band $K$ enters through the spectral test [3, `Comparison.TagTest`]. Take $\ell\in K$, a field $k$ with $q\ne0$ in $k$, a virtual spectral algebra $\mathcal A$ of cutoff $m$ as in [3, `Activation.Transfer.Defs`] and a $k$-algebra map $\phi:k^E\to\mathcal A$. For $\iota:\mathbb Z\to k$ the canonical map put $\widehat x=\phi(\iota\circ x)$. Write $\Sigma_a(z)$ for the spectrum at index $a$. A momentum $\xi$ has coordinates $\xi(u)$ in the extended real line, obtained by taking the closure of the maps $u\mapsto u\cdot p$ for planar $p$ in the product topology. Put $f=\xi(e_1)$. The test assumes
$$
\begin{aligned}
 V^{\mathrm{c}}\text{ holds } x:E\to k\text{ at }u,\quad \xi(u)>3/4
 &\quad\Longrightarrow\quad \xi\notin\Sigma_m(\phi(x)),\\
 f\in\mathbb R,\quad \ell f\in S_i,\quad \xi(v_i e_1)>3/4
 &\quad\Longrightarrow\quad \xi\notin\Sigma_1(\widehat x_i).
\end{aligned}
$$
These implications must hold for every momentum and all indicated signals and sites. Admissibility requires that every such test satisfy
$$
 f=1\quad\Longrightarrow\quad
 \xi\notin\Sigma_m(\widehat y_j)\qquad(1\le j\le r).
$$
Let $\mathcal G_{\Pi,C}(\mathfrak s)$ be the set of all resulting gains. Neither the size conditions nor the test assumes (3).

**Rational inputs.** Every prime splits completely over $\mathbb Q$. The Galois group has one element and the field degree is one, so the comparison uses exactly $w(p)$ and the main term $\log q$. Its prime distribution input [3, `Chebotarev`] consists of a lower estimate for each fixed band and the existence of an auxiliary prime.

The series $\mathcal P(z)=\sum_p p w(p)p^{-z}$ has nonnegative coefficients and $\mathcal P(z)-1/(z-1)$ extends holomorphically across each point of the line of real part one. The Wiener–Ikehara argument in [3, `Primes.ChebotarevProof`] gives
$$
A(x)=\sum_{p\le x}p w(p)\sim x.
$$
For fixed $0<a<d$ partial summation yields
$$
\sum_{a<sp\le d}w(p)=
\frac{A(d/s)}{d/s}-\frac{A(a/s)}{a/s}
+\int_{a/s}^{d/s}\frac{A(x)}{x^2}dx
\longrightarrow\log(d/a)\qquad(s\downarrow 0).
$$
Summing over a fixed band with the left endpoints omitted gives the required lower bound by any number strictly below its logarithmic length. Also $A(e^{2y^2})>A(e^{y^2})$ for all large $y$, giving the auxiliary prime with $y^2\le\log p\le2y^2$.

For the digit data [3, `DigitPrime`], identify the ring of integers of $\mathbb Q$ with $\mathbb Z$. Use $(q)$ as the prime ideal, $q^j$ as generator of its $j$th power and ordinary reduction modulo $q^j$. The kernel is $(q)^j$, and $0,\ldots,q^j-1$ give representatives. The digit cost is $\log q$. The representatives have modulus at most $e^{j\log q+1}$, and the generator lies between $e^{j\log q-1}$ and $e^{j\log q+1}$, as required.

**Arithmetic upper bound.** The rational inputs give a pair $\Pi$ such that for every fixed $C$ there exists $B_C\in\mathbb R$ with the following property at all sufficiently large scales.
$$
 (3)\quad\Longrightarrow\quad\mathcal G_{\Pi,C}(\mathfrak s)
 \subseteq(-\infty,B_C].\tag{4}
$$
To compute $B_C$, follow [3, `Activation.Theorem`] and choose the auxiliary prime $p_0$ with $m^2\le\log p_0\le 2m^2$. The lower inequality permits extraction and the upper one permits the use of (3) in the estimate for the outputs. The height bound suffices since
$$
 m\log q+C\sqrt{\log m}\le m(\log q+C).
$$
Write $P_0,P_1$ for the limiting normalized pressures of the two successive systems of auxiliary measurements in [3, `Activation.Sensor.Defs`], including the price of $V$. The first covers the residues. The second extends the first to cover the outputs at $p_0$. With extraction tolerance one, the estimates of [3, `Activation.Low.Statement`], [3, `Activation.High.Statement`] and [3, `Activation.Extraction.Statement`] give, respectively,
$$
 P_0\le h_0(V)+B_{\mathrm{low}}+r,\qquad
 P_1\le P_0+3r,\qquad h_1(V^+)\le P_1+r.
$$
Only the middle estimate requires (3). Subtracting $h_0(V)+B_{\mathrm{low}}$ and dividing by $r$ gives $G\le1+3+1=5$. The statement [3, `arithmeticBound`] leaves $B_C$ unspecified.

**Geometric lower bound.** For every pair $\Pi$ the construction in [3, `gainLowerBound`] supplies a fixed $C$ such that for each $R\in\mathbb R$, at all sufficiently large scales,
$$
 \mathcal G_{\Pi,C}(\mathfrak s)\cap[R,\infty)\ne\varnothing.\tag{5}
$$
To see how the gain grows, write $N=mb^2$ for the digit precision in this section and set
$$
 a_m=\lfloor\sqrt{\log m}\rfloor,\quad
 d_m=(\log m)^{1/4},\quad
 \Delta=\frac12\int_2^3\frac{dt}{(1+t^2)^{3/2}}
 =\frac12\left(\frac3{\sqrt{10}}-\frac2{\sqrt5}\right)>0.
$$
The integral is the mass of the horizontal coordinate on the arc $2\le\tan\theta\le3$ in the first quadrant, with measure $d\theta/2$. In [3, `DigitSum.Diagonal`] each output starts with two blocks of digits,
$$
 y_j=u_j+q^m v_j',\qquad 0\le u_j<q^m,\quad 0\le v_j'<q^{a_m}.
$$
The digit construction [3, `hasDigitCircuits`] supplies a fixed integer $D_0\ge0$. Take an integer $C>\max(\log q,D_0+3)$. At each sufficiently large scale choose $r$ large enough for all the finitely many digit steps. Let $G_j$ denote the gain of the intermediate data at precision $j$ and $R_j$ the price over $\mathbb F_q$ of reading the accumulated residues modulo $q^j$ in the final view at this step. The initial construction [3, `DigitSum.Diagonal`] and the induction [3, `DigitSum.Successor`] maintain $G_j+R_j/r\ge Q_j$, where [3, `DigitSum.Invariant`] defines
$$
 Q_j=\left(j+\frac{a_m}{100}\right)\Delta\log q
     -\frac{2(2D_0+\log q)}{N-j+1},\qquad m\le j\le N.
$$
The successive deductions telescope. For $m\le j<N$ the increment is
$$
 Q_{j+1}-Q_j=\Delta\log q-
 \frac{2(2D_0+\log q)}{(N-j)(N-j+1)}.
$$

At precision $N$ the residue is read in three parts. The accumulated integer $w$ satisfies $|w|\le q^N e^{d_m+2}$ by [3, `DigitSum.Estimates`] and [3, `DigitSum.Invariant`]. The three representatives give
$$
 w=z_1+z_2+z_3+q^N c,\qquad 0\le z_i<q^N.
$$
Thus $|c|\le e^{d_m+2}+3$. The construction [3, `DigitSum.Carry`] allows the larger set $\mathcal B$ of integers with $|c|\le e^{d_m+4+\log 3+\log 2}$, since the digit bound over $\mathbb Q$ has constant one. Counting integers gives
$$
 \log|\mathcal B|\le d_m+4+2\log 3+\log 2.
$$
The construction in [3, `Comparison.FrameExistence`] allows the angular profile $F$ for the read to have mass
$$
 \mu(F)=\frac12\int_0^{2\pi} F(\omega_\theta)d\theta\le\Delta+1/N.
$$
The final estimate in [3, `DigitSum.Carry`] subtracts the read and carry costs from $Q_N$. Thus one admissible configuration has
$$
\begin{aligned}
 G&\ge Q_N-N(\log q)\mu(F)-\log|\mathcal B|\\
  &\ge\frac{\Delta\log q}{100}a_m-d_m
       -4D_0-3\log q-4-2\log 3-\log 2.
\end{aligned}\tag{5a}
$$
The terms $N\Delta\log q$ cancel. Since $d_m=o(a_m)$, the right side tends to infinity for fixed $q,D_0$. This gives (5) with $C$ independent of $R$.

**Proposition 7.** There is an integer $n_0=n_0(q,J,\kappa)$ such that for $n\ge n_0$ and $b=q^n$, no choice of a family $D$ as in Section 1, a regular band $H$ and an admissible $W$ satisfies (1).

*Proof.* If (1) holds, Lemma 6 supplies $L,K$ with (3). Since $m=q^{nJ}$, these bands and $H$ give an allowed scale. Take $\Pi$ from (4). For this pair choose $C$ from (5), obtain $B_C$ from (4) and set $R=B_C+1$. For large $n$ the two bounds apply to the same configuration, giving
$$
 B_C+1\le\frac{h_1(V^+)-h_0(V)-B_{\mathrm{low}}}{r}\le B_C.
$$
In the explicit calculation one can take $B_C=5$ and $R=6$. The threshold in Lemma 6 depends only on $q,J$. Once $\Pi,C,B_C,R$ are fixed, the thresholds in (4) and (5) are uniform in the bands. Thus $n_0$ is independent of $D,H,W$.

*Proof of Theorem 1.* Fix a prime $q\ge 10^6$ and the two-point average of Section 1. For each integer $J\ge 10^5$ and each $\kappa>0$, Proposition 7 excludes (1) along all sufficiently large powers $b=q^n$. The criterion in Section 3 applies.

## 6. Formal verification

The Lean theorem `lindelof` proves the critical-line predicate in PaperLib [4] using Mathlib [5], Tau Ceti [6] and a port of the proofs cited from [3]. The file `StandardImports.lean` checks Theorem 1 with all quantifiers explicit. The check in `IndependentProof.lean` follows types and proof terms through opaque declarations to the proofs of (4) and (5). The deduction uses neither the Riemann hypothesis nor the generalized Riemann hypothesis. Lean replayed the proof in an empty kernel environment. Nanoda checked the export separately.

The proof sources [7] include [Proposition 4](https://github.com/phense/math-papers/blob/1daf047be2b907523cc65b5a5b9c6e95b93487b7/01-lindelof-hypothesis/lean/LindelofHypothesis/VisibleZero.lean#L157), [the criterion in Section 3](https://github.com/phense/math-papers/blob/1daf047be2b907523cc65b5a5b9c6e95b93487b7/01-lindelof-hypothesis/lean/LindelofHypothesis/AveragedCriterion.lean#L84) and [the two-point specialization](https://github.com/phense/math-papers/blob/1daf047be2b907523cc65b5a5b9c6e95b93487b7/01-lindelof-hypothesis/lean/LindelofHypothesis/LindelofProof.lean#L16).

For the main theorem, `#print axioms` returns

```
'MathPapers.LindelofHypothesis.lindelof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**AI-assistance disclosure.** Peter Hense is the sole author and takes responsibility for the manuscript and formalization. Under his direction, AI coding agents including OpenAI Codex developed proof arguments, wrote Lean code and drafted the manuscript. The Lean 4.36.0 kernel independently verified the proof. The `#print axioms` audit identified the dependencies shown above.

## References

1. Ernst Lindelöf. [Quelques remarques sur la croissance de la fonction ζ(s)](https://denisevellachemla.eu/Lindelof.pdf). Bulletin des sciences mathématiques, 2e série, 32 (1908), 341–356. Transcription by Denise Vella-Chemla, 2022.

2. OpenAI. [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). Preprint, 2026. Sections 1, 3 and 5.

3. OpenAI. [The extended Riemann hypothesis for Dedekind zeta functions, Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). Revision 0a7d702ba75d, 2026. Primes, Price, Activation, Comparison and DigitSum.

4. Google DeepMind. [Formal Papers, PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). Revision 5db6070952ae, 2026. Lindelof, ConditionalBounds, Littlewood, ZetaBounds and ZetaMellinIdentities.

5. The Mathlib Community. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib). Version 4.36.0, revision fc4f59e577fe, 2026.

6. Tau Ceti Project. [Tau Ceti, BranchLogRoot](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/BranchLogRoot.lean). Revision d91980bdc255, 2026.

7. Peter Hense. The Lindelöf hypothesis via averaged prime sums (Lean 4 proof). Version 1.0.0, Zenodo, 2026. [DOI 10.5281/zenodo.25193490](https://doi.org/10.5281/zenodo.25193490).
