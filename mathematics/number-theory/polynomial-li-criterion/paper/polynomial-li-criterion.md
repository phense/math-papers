# Polynomial Sampling of Li Coefficients

Peter Hense

2026-12-28

## Abstract

Eventual nonnegativity of the Li coefficients at square indices is equivalent to the Riemann hypothesis. The equivalence holds for every nonconstant $P\in\mathbb Z[X]$ with positive leading coefficient and a root modulo every integer $m>1$. This includes all such polynomials with $P(0)=0$. If the hypothesis fails, let $M$ be the greatest modulus of $1-1/\rho$ over the nontrivial zeros and let $D$ count the zeros attaining it, with multiplicity. For every real $c<D$, the inequality $\lambda_{P(k)}<-cM^{P(k)}$ holds with bounded gaps in $k$, hence on a set of positive lower density. The limit superior of $-\lambda_{P(k)}/M^{P(k)}$ is $D$, and the negative part has exponential rate $M$. For general reflected multisets the modular condition is necessary as well as sufficient for a universal test. A missing modulus gives a finite counterexample of nonreal points in the open critical strip. We also describe the cluster set for a fixed multiset and an arbitrary growing polynomial. The proofs of these results in Lean 4 use only its standard axioms.

**MSC 2020** 11M26, 11K06, 37B20, 68V20

**Keywords** Li coefficients, Riemann hypothesis, polynomial recurrence, Lean 4

## 1. Signs at polynomial indices

Let $\rho$ run through the nontrivial zeros of the Riemann zeta function with analytic multiplicity. Write RH for the assertion that every such zero has real part $1/2$. We use the normalization

$$
w(\rho)=1-\frac1\rho,\qquad
\lambda_n=\sum_\rho \mathrm{Re}\bigl(1-w(\rho)^n\bigr)
\quad(n\ge 1).
\tag{1}
$$

The series of real parts in (1) converges absolutely. Section 7 identifies this sum with the derivative definition of Li [1, (1.1)]. In particular the index $n$ here corresponds to degree $n-1$ in the generating function.

Li [1, Theorem 1] tests all positive indices. If RH fails, the argument of Bombieri and Lagarias [2, Theorem 1 and Corollary 1] finds large negative values by approximating the arguments of a finite group of complex numbers simultaneously. Their proof uses inverse powers. Since reflection permutes the zeros and $w(1-\rho)=w(\rho)^{-1}$, the two conventions agree for zeta. Hense [3, Theorems 4.1 and 4.2] gives a Lean proof for the complete sequence. In the usual box argument the approximating exponent is a difference of two indices. Even when both indices are squares, their difference need not be a square.

Throughout the paper $P\in\mathbb Z[X]$ has positive degree and positive leading coefficient. A sample is taken at an integer $k\ge 1$ with $P(k)>0$. The omitted parameters form a finite set since $P(k)\to+\infty$. Call $P$ **intersective** if

$$
\text{for every integer } m>1 \text{ there exists } x\in\mathbb Z
\text{ with } m\mid P(x).
\tag{2}
$$

Taking $x=0$ shows that (2) holds whenever $P(0)=0$.

**Theorem 1 (Polynomial Li test).** For each intersective $P$,

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\lambda_{P(k)}\ge 0\quad\text{for all sufficiently large valid }k.
\tag{3}
$$

Under RH every valid sample is strictly positive. If RH fails, the maximum and the multiplicity

$$
M=\max_\rho |w(\rho)|,\qquad
D=\mathop{\mathrm{card}}\lbrace \rho: |w(\rho)|=M\rbrace
\tag{4}
$$

satisfy $M>1$ and $1\le D<\infty$. For every real $c<D$ there is an integer $B\ge 1$ such that

$$
\begin{aligned}
E_c(P)&=\lbrace k\ge 1:P(k)>0,\quad\lambda_{P(k)}<-cM^{P(k)}\rbrace,\\
\mathop{\mathrm{card}}\bigl(E_c(P)\cap(a,a+N]\bigr)&\ge \lfloor N/B\rfloor
\qquad(a,N\in\mathbb Z_{\ge 0}).
\end{aligned}
\tag{5}
$$

For every $d>D$ one has $|\lambda_n|<dM^n$ for all sufficiently large $n$. Along the sample we have

$$
\begin{aligned}
\limsup_{k\to\infty}\frac{-\lambda_{P(k)}}{M^{P(k)}}&=D,\\
\limsup_{k\to\infty}\max(1,-\lambda_{P(k)})^{1/P(k)}&=M.
\end{aligned}
\tag{6}
$$

Here $M$ and $D$ are independent of $P$. The block length $B$ can depend on $P$, $c$ and the zeros. Taking $a=0$ in (5) gives lower natural density at least $1/B$ in the parameter $k$. In particular, if RH fails, every sufficiently long block of consecutive positive integers contains a $k$ with $\lambda_{k^2}<-M^{k^2}/2$. The set of squares itself has density zero among the positive integers. The theorem supplies no finite cutoff at which positive samples certify RH.

Voros [4, arXiv v2, (1), (14) and (18)] describes exponential oscillations for the full sequence. For $\rho=1/2+i\tau$ his ratio $(\tau+i/2)/(\tau-i/2)$ is $w(\rho)$. The last of those formulas displays the power sum with a plus sign. In (1) each dominant power enters with a minus sign. The expansion at a pole confirms this sign. A term $1/(z-b)$ in a logarithmic derivative contributes $-b^{-n}$ to the coefficient of $z^{n-1}$. Reflection exchanges $w$ with $w^{-1}$. We keep a finite signed sum and an absolute bound on the error, including when the sum vanishes.

Lagarias [5, (1.4)–(1.8) and Theorem 2.4, (2.20)–(2.22)] treats generalized Li coefficients, including those of automorphic $L$-functions. His tests concern all positive orders.

For the full sequence, kenan.works [6, “The nearest shell keeps coming back”] obtains bounded gaps between exponentially negative terms by compactness of the cyclic orbit closure. The smallest interior radius there is $1/M$ by reflection. That argument covers $P(k)=k$. A set with bounded gaps can miss every square, as the nonsquares do. We ask which polynomial samples recover both the line condition and the size of its failure.

## 2. A universal test for reflected multisets

An indexed family $(\rho_i)_{i\in I}$ represents a multiset. Equal values at different indices count separately. Assume that no $\rho_i$ is zero and that

$$
\sum_{i\in I}\frac{1+|\mathrm{Re}(\rho_i)|}{(1+|\rho_i|)^2}<\infty.
\tag{7}
$$

This is the absolute weight of Bombieri and Lagarias [2, Theorem 1]. We call the family reflected if

$$
\text{for each }i\text{ there exists }j
\text{ with }\mathrm{Re}(\rho_j)=1-\mathrm{Re}(\rho_i).
\tag{8}
$$

Only the support of the real parts enters (8). Neither equal multiplicities on opposite sides nor a bound on the real parts is required. Write $w_i=w(\rho_i)$ and $L_n=\sum_i\mathrm{Re}(1-w_i^n)$. Expanding $|\rho_i-1|^2$ and dividing by $|\rho_i|^2$ gives

$$
|w_i|^2=1+\frac{1-2\mathrm{Re}(\rho_i)}{|\rho_i|^2}.
\tag{9}
$$

Thus every $w_i$ lies in the closed unit disk precisely when every $\mathrm{Re}(\rho_i)\ge 1/2$. Under (8) this means that every point lies on the line. A point at $1$ causes no problem in (1). We use the reciprocal identity only for pairs avoiding both $0$ and $1$.

**Theorem 2 (Universal sampling).** For a polynomial $P$ of positive degree and positive leading coefficient the following conditions are equivalent.

1. The polynomial satisfies (2).
2. For every reflected multiset of nonzero points satisfying (7), eventual nonnegativity of $L_{P(k)}$ at valid parameters is equivalent to $\mathrm{Re}(\rho_i)=1/2$ for all $i$.
3. The same equivalence holds for every finite multiset of nonreal points in $0<\mathrm{Re}(\rho)<1$ that is invariant, with multiplicity, under both conjugation and $\rho\mapsto1-\rho$.

Under condition 1, any multiset in condition 2 with a point off the line satisfies (4)–(6) with $L$ in place of $\lambda$, including the all-index upper bound of Theorem 1. If $P$ misses zero modulo $m>1$, there is a multiset in condition 3 with all $4m$ points off the line and $L_{P(k)}=4m$ at every valid parameter.

The necessity in Theorem 2 concerns the whole class. For example, an individual family whose dominant transformed points are positive real numbers needs no congruence condition to make their powers positive. Theorem 3 describes the dependence on the particular family.

For a polynomial that satisfies (2) without a rational root, take the example in Berend and Bilu [7, Example 1],

$$
P(X)=(X^2-13)(X^2-17)(X^2-221).
\tag{10}
$$

None of the three integers is a square. At any odd prime $p$ other than $13$ and $17$, one of $13,17,13\cdot17$ is a nonzero square modulo $p$, since the nonzero squares have index two. At $13$ use $17\equiv 2^2$, and at $17$ use $13\equiv 8^2$. If $x^2\equiv b\bmod p^a$ and $p\nmid 2x$, replacing $x$ by $x+tp^a$ changes the square modulo $p^{a+1}$ by $2xtp^a$, so one choice of $t\bmod p$ lifts the root. At $2$ start with $17\equiv1\bmod 8$. For $a\ge3$ adding $2^{a-1}$ to an odd root changes its square by $2^a$ modulo $2^{a+1}$. Combine these prime-power roots by the Chinese remainder theorem to obtain (2) for every modulus.

## 3. The dominant circle and the remainder

Consider any family $(w_i)$ in $\mathbb C$, set $u_i=1-w_i$ and put $t_n(w)=\mathrm{Re}(1-w^n)$ for $n\ge0$. We first work with the condition

$$
\sum_i \bigl(|\mathrm{Re}(u_i)|+|u_i|^2\bigr)<\infty.
\tag{11}
$$

When $u_i=1/\rho_i$ the summand in (11) is $(1+|\mathrm{Re}(\rho_i)|)/|\rho_i|^2$. It dominates the weight in (7). Under (7) only finitely many $|\rho_i|<1$ are possible, since each corresponding weight exceeds $1/4$. For $|\rho_i|\ge1$ the ratio of the two weights is at most four. Thus (7) and (11) are equivalent for nonzero $\rho_i$.

There is also a criterion in terms of just two orders. With $x=\mathrm{Re}(u)$ and $w=1-u$,

$$
t_1(w)=x,\qquad t_2(w)=2x-\mathrm{Re}(u^2),\qquad
|u|^2=2x^2-2x+t_2(w).
\tag{12}
$$

The first two equalities show that (11) implies absolute summability of $t_1$ and $t_2$. Conversely $\sum_i|x_i|<\infty$ implies $\sum_i x_i^2<\infty$ since $|x_i|\le1$ off a finite set. The last equality gives (11) as soon as $\sum_i|t_2(w_i)|<\infty$ as well.

Suppose (11) holds and some $|w_i|>1$. For each $b>1$ there are only finitely many $i$ with $|w_i|\ge b$, because $|u_i|\ge b-1$ on this set. Taking $b$ equal to the modulus of one point outside the disk gives an attained maximum $M>1$. Write

$$
F=\lbrace i:|w_i|=M\rbrace,\qquad
D=\mathop{\mathrm{card}}F,\qquad v_i=w_i/M\quad(i\in F).
$$

To find a gap, choose $1<b<M$ and adjoin $b$ to the finite set of moduli in $[b,M)$. Its maximum $r$ satisfies $1<r<M$ and $|w_i|\le r$ for $i\notin F$. Define for every $j\in\mathbb Z$

$$
S(j)=\sum_{i\in F}\mathrm{Re}(v_i^j).
\tag{13}
$$

All $v_i$ have modulus one, so $|S(j)|\le D$ and $S(0)=D$.

**Theorem 3 (Cluster values for a fixed family).** Assume (11) and $M>1$ as above. Put $L_n=\sum_i t_n(w_i)$. For every $P$ of positive degree and positive leading coefficient the set of cluster points of $-L_{P(k)}/M^{P(k)}$ is

$$
\overline{\lbrace S(P(j)): j\in\mathbb Z\rbrace}.
\tag{14}
$$

Every neighborhood of each point of (14) is visited with bounded gaps in the positive parameter $k$. The integer $j$ in (14) may be negative, and no modular hypothesis is needed.

The following bound controls the remainder and proves absolute convergence of $L_n$.

**Lemma 4 (Real-part estimate).** If $r>1$ and $|w|\le r$, then for all $n\ge0$

$$
|t_n(w)|\le r^n W_r(w),\qquad
W_r(w)=\frac{|\mathrm{Re}(1-w)|}{r-1}+
       \frac{|1-w|^2}{(r-1)^2}.
\tag{15}
$$

**Proof.** Write $u=1-w$. The geometric sum gives $|1-w^j|\le |u|(r^j-1)/(r-1)$, including $j=0$. The identity $w^ju=u-(1-w^j)u$ separates the first-order term. It gives

$$
\begin{aligned}
|t_{j+1}(w)-t_j(w)|
&\le |\mathrm{Re}(u)|+|1-w^j| |u|\\
&\le r^j\left(|\mathrm{Re}(u)|+\frac{|u|^2}{r-1}\right).
\end{aligned}
$$

Summing from $j=0$ to $n-1$ gives (15), since $t_0=0$ and $\sum_{j=0}^{n-1}r^j\le r^n/(r-1)$. $\square$

Under (11) only finitely many $|w_i|$ exceed $2$. Applying (15) to the rest proves absolute summability for each $n$. In the presence of a dominant circle use the separating radius $r$ above. The terms in $F$ sum to $D-M^nS(n)$ exactly. Hence

$$
\begin{aligned}
|L_n+M^nS(n)|&\le Cr^n,\\
C&=D+\sum_{i\notin F}W_r(w_i)<\infty.
\end{aligned}
\tag{16}
$$

Bombieri and Lagarias [2, proof of Theorem 1, last estimate before Corollary 1] obtain a polynomial factor in their bound for the smaller terms. Equation (15) keeps the chosen separating radius and removes that factor. In particular

$$
\left|\frac{-L_n}{M^n}-S(n)\right|\le C(r/M)^n.
\tag{17}
$$

This bound is uniform even at orders where the dominant powers cancel.

## 4. Simultaneous returns

A set of nonnegative integers has bounded gaps, or is syndetic, if some $L\ge0$ has the property that each interval $[a,a+L]$ with $a\ge0$ integral meets the set. We need two facts about polynomial powers. The first gives bounded gaps near any attained value. The second puts the identity in the closure when (2) holds.

**Lemma 5 (Returns to an attained value).** Let $z$ belong to a compact Hausdorff topological group, $Q\in\mathbb Z[X]$ and $j\in\mathbb Z$. For any neighborhood $U$ of $z^{Q(j)}$ the set of nonnegative $k$ with $z^{Q(k)}\in U$ has bounded gaps.

**Proof.** For polynomial phases on the circle, Bergelson, Hindman and Strauss [8, Lemmas 3.5–3.6] prove the idempotent limit and a stronger statement about translated return sets.

First take $j=0$. Write $\beta\mathbb N_0$ for the ultrafilters on $\mathbb N_0=\mathbb Z_{\ge0}$. Its basic clopen sets are $[A]=\lbrace p:A\in p\rbrace$ for $A\subseteq\mathbb N_0$. This space is compact Hausdorff. Indeed membership indicators embed it as a closed subset of the product of copies of $\lbrace0,1\rbrace$ indexed by the subsets of $\mathbb N_0$. The equations for the empty set, complements and finite intersections are closed and characterize those indicators. Define addition by

$$
A\in p+q\quad\Longleftrightarrow\quad
\lbrace s:\lbrace t:s+t\in A\rbrace\in q\rbrace\in p.
\tag{18}
$$

The operations on sets in (18) preserve intersections and complements, so this defines an ultrafilter. Expanding (18) twice reduces associativity to $(s+t)+u=s+(t+u)$. For fixed $q$ the map $p\mapsto p+q$ is continuous, since the inverse image of a basic clopen set is again basic.

Every nonempty closed subsemigroup contains an idempotent. To see this, choose a minimal nonempty closed subsemigroup $K$ inside it by the chain intersection property of compact sets and Zorn's lemma. For $p\in K$, the set $K+p$ is compact and closed under addition, since $(x+p)+(y+p)=(x+p+y)+p$. Minimality gives $K+p=K$. Thus $\lbrace x\in K:x+p=p\rbrace$ is another nonempty closed subsemigroup. It equals $K$, so $p+p=p$.

For a map $f$ into a compact Hausdorff space, write $\lim_p f$ for the unique point whose every neighborhood has inverse image in $p$. Existence follows by intersecting the closed sets $\overline{f(A)}$ over $A\in p$, and disjoint neighborhoods give uniqueness. By (18),

$$
\lim_{p+q} f=\lim_{s\to p}\lim_{t\to q}f(s+t).
\tag{19}
$$

Indeed if an open set contains the outer limit, the set of $s$ for which it contains the inner limit belongs to $p$. For each of these $s$ the corresponding set of $t$ belongs to $q$. This is the iterated limit identity of Schnell [9, Lemma 3].

Take $f(t)=z^{Q(t)}$, fix $p+p=p$ and put $x=\lim_p f$. We show by induction on the degree that $x=z^{Q(0)}$. The assertion holds for constant polynomials. For fixed $s$ the polynomial $Q(X+s)-Q(X)$ has smaller degree. Indeed the leading terms cancel, including the case $s=0$ where the difference vanishes. The induction hypothesis and continuity of multiplication give

$$
\lim_{t\to p}f(s+t)
=x z^{Q(s)-Q(0)}=x f(s)z^{-Q(0)}.
$$

Taking the outer limit in (19) gives $x=x x z^{-Q(0)}$. Cancellation gives $x=z^{Q(0)}$. No commutativity of the ambient group is needed.

It follows that $A=\lbrace k:f(k)\in U\rbrace$ belongs to every idempotent. If $A$ had arbitrarily long gaps, each set

$$
T_\ell=\lbrace a:[a,a+\ell]\cap A=\varnothing\rbrace
\qquad(\ell\in\mathbb N_0)
$$

would be nonempty. The nested clopen sets $[T_\ell]$ would have nonempty intersection. This intersection is a subsemigroup. In fact, for any fixed $s$, membership of $t$ in $T_{\ell+s}$ implies $s+t\in T_\ell$. Hence if $q$ belongs to the intersection then so does $p+q$ for every $p$, by (18). An idempotent in the intersection would contain both $A$ and $T_0=\mathbb N_0\setminus A$, a contradiction.

For general $j$ apply the result at zero to $Q(X+j)$. If the resulting gap bound is $L$, look for a returning $t$ in $[a+|j|,a+|j|+L]$. Then $k=t+j$ lies in $[a,a+2|j|+L]$. This proves the claim even for negative $j$. $\square$

**Lemma 6 (Returns to the identity).** Let $z_1,\ldots,z_s$ be complex numbers of modulus one. If $P$ satisfies (2), then for every neighborhood $U$ of $(1,\ldots,1)$ the set

$$
\lbrace k\in\mathbb N_0:(z_1^{P(k)},\ldots,z_s^{P(k)})\in U\rbrace
\tag{20}
$$

has bounded gaps.

**Proof.** For $P(0)=0$, apply Lemma 5 on the product of circles at $j=0$. In general one integer $j$ mapping into the interior of $U$ suffices, again by Lemma 5. Bergelson, Leibman and Lesigne [10, Theorem 1.1 and Proposition 4.3] treat more general systems. We give the calculation for the torus to account for all rational relations.

Write $e(t)=\exp(2\pi i t)$ and $z_i=e(\alpha_i)$. Choose a basis $1,\beta_1,\ldots,\beta_d$ for the rational span of $1,\alpha_1,\ldots,\alpha_s$. Clear denominators once, obtaining

$$
q\alpha_i=b_i+\sum_{\nu=1}^d b_{i\nu}\beta_\nu,
\qquad q\ge1,\qquad b_i,b_{i\nu}\in\mathbb Z.
\tag{21}
$$

Choose an integer $a$ with $q\mid P(a)$, taking $a=0$ if $q=1$. The polynomial $Q(t)=P(a+qt)/q$ is integral. Its constant coefficient is integral by choice of $a$, and each nonconstant coefficient of $P(a+qt)$ contains a factor $q$. Its leading coefficient is the leading coefficient of $P$ times $q^{\deg P-1}$. On this progression

$$
z_i^{P(a+qt)}=\prod_{\nu=1}^d e\bigl(Q(t)\beta_\nu\bigr)^{b_{i\nu}}.
\tag{22}
$$

If $d=0$ these products are one. Otherwise, by continuity of the monomials it suffices to place all $Q(t)\beta_\nu$ within some $\delta\in(0,1/2)$ of integers.

Let $f$ be a real polynomial of positive degree with irrational leading coefficient. Then $N^{-1}\sum_{t=1}^N e(f(t))\to0$. For degree one this follows by summing a geometric progression with ratio different from one. For higher degrees put $u_t=e(f(t))$ and fix $H\ge1$. Replacing $u_t$ in the average by $H^{-1}\sum_{h=1}^H u_{t+h}$ changes the average by at most $(H+1)/N$, because a shift by $h$ changes at most $2h$ terms. Cauchy–Schwarz bounds the squared modulus of this average by

$$
\frac1H+\frac{2}{H^2}\sum_{1\le h<l\le H}
\left|\frac1N\sum_{t=1}^N e\bigl(f(t+l)-f(t+h)\bigr)\right|.
$$

If $f$ has degree $b$ and leading coefficient $\theta$, each difference has degree $b-1$ and irrational leading coefficient $b(l-h)\theta$. Induction leaves a limit superior at most $1/H$ for the squared modulus. Let $H$ tend to infinity.

Apply this to $f(t)=Q(t)\sum_\nu h_\nu\beta_\nu$ for every nonzero $h\in\mathbb Z^d$. The linear combination is irrational by the choice of basis. Hence on the orbit $Q(t)\beta$, where $\beta=(\beta_1,\ldots,\beta_d)$, the average of each trigonometric polynomial tends to its constant coefficient. Use

$$
K_b(y)=\prod_{\nu=1}^d
\left(\frac{1+\cos(2\pi y_\nu)}2\right)^b
\qquad(b\ge1).
$$

Each factor equals $4^{-b}|1+e(y_\nu)|^{2b}$. Its constant coefficient is $4^{-b}\binom{2b}{b}\ge1/(2b+1)$ since the central binomial coefficient is the largest of the $2b+1$ coefficients summing to $4^b$. Off the desired box $K_b\le(\cos^2(\pi\delta))^b$. For sufficiently large $b$ this is less than $(2b+1)^{-d}$, a lower bound for the limiting average of $K_b$. Some orbit point must therefore enter the box. Equation (22) and Lemma 5 finish the proof. $\square$

For squares one can take $k=qt$. The rational part of every angle vanishes on this progression. The integer matrix in (21) retains all the remaining rational relations.

## 5. Counting negative samples

**Proof of Theorem 3.** Let $x$ belong to (14) and let $\varepsilon>0$. Choose $j\in\mathbb Z$ such that $|S(P(j))-x|<\varepsilon/2$. The map

$$
(y_i)_{i\in F}\longmapsto\sum_{i\in F}\mathrm{Re}(y_i)
$$

is continuous. Its inverse image of $(x-\varepsilon/2,x+\varepsilon/2)$ is an open neighborhood of $(v_i^{P(j)})_{i\in F}$. By Lemma 5 the inequality $|S(P(k))-x|<\varepsilon/2$ holds with bounded gaps in $k$. For all sufficiently large $k$, the index $P(k)$ is positive and the right side of (17) is smaller than $\varepsilon/2$. The triangle inequality then gives

$$
\left|\frac{-L_{P(k)}}{M^{P(k)}}-x\right|<\varepsilon
$$

at all these returns. Removing the first $K$ integers from a set with gap bound $L$ costs at most $K$ in the bound, by looking for a hit starting at $a+K$. Thus every neighborhood of $x$ is visited with bounded gaps. Conversely, along any subsequence on which the normalized coefficients converge, (17) makes $S(P(k))$ converge to the same point. This proves (14). $\square$

**Proof of Theorem 2, sufficiency.** Assume (2), (7) and (8). If every real part is $1/2$, equation (9) gives $|w_i|=1$, so $\mathrm{Re}(w_i^n)\le1$ at every order. Thus $L_n\ge0$. If some point is off the line, (8) places a point to the left of the line. Equations (9) and (11) then give $M>1$ and the finite nonempty set $F$ of Section 3.

Fix $c<D$ and put $b=(c+D)/2$. At the identity the real-part sum on the product of circles equals $D>b$. Lemma 6 puts $S(P(k))>b$ with bounded gaps. For all sufficiently large $k$, estimate (17) has right side less than $b-c$, and hence

$$
-\frac{L_{P(k)}}{M^{P(k)}}>S(P(k))-(b-c)>c
\tag{23}
$$

at those returns. After deleting the exceptional prefix we still have a gap bound $L$. Put $B=L+1$. The disjoint blocks

$$
(a+jB,a+(j+1)B],\qquad 0\le j<\lfloor N/B\rfloor,
$$

each contain a hit, by applying the gap bound at $a+jB+1$. This proves (5) for $L_n$. In particular the lower natural density is

$$
\liminf_{N\to\infty}
\frac{\mathop{\mathrm{card}}(E_c(P)\cap[1,N])}{N}\ge \frac1B>0.
\tag{24}
$$

Since $D\ge1$, the single choice $c=1/2$ contradicts eventual nonnegativity. This proves condition 2. Condition 3 follows because reflection implies (8) and a finite multiset in the open strip satisfies (7) and avoids zero.

For every $d>D$, (17) gives $|L_n|/M^n\le D+C(r/M)^n<d$ eventually. Combining this upper bound with (23) for every $c<D$ gives the first equality of (6). For the second, once $n$ is large we have

$$
\max(1,-L_n)^{1/n}\le (D+1)^{1/n}M.
$$

On infinitely many samples, (23) gives the lower bound $(1/2)^{1/P(k)}M$. Both scalar factors tend to one. This proves the rate and completes the quantitative part of Theorem 2. $\square$

The strict range $c<D$ cannot be extended to $c=D$ for the whole class. If all $|w_i|\le1$ off $F$, their real summands are nonnegative, so

$$
L_n\ge D-M^n S(n)\ge D-DM^n>-DM^n.
\tag{25}
$$

Section 6 gives such an example with four nonreal points in the open strip.

## 6. A missed residue and a finite obstruction

**Proof of Theorem 2, necessity.** Suppose $m>1$ and $m\nmid P(x)$ for every integer $x$. Put

$$
\eta=e(1/m),\qquad s=e(1/(4m)),\qquad
v_j=s\eta^j\quad(0\le j<m).
\tag{26}
$$

Since $v_j^{2m}=-1$, none of the $v_j$ is real. For $R>0$ define $\rho_j=(1-Rv_j)^{-1}$. These points are nonreal. At $R=1$ their real parts are $1/2$ by (9). By finiteness we may choose one $R>1$ sufficiently close to one that all real parts stay positive. Since $|w(\rho_j)|=R$, equation (9) now makes each real part strictly less than $1/2$.

For each $j$ include the four entries

$$
\rho_j,\qquad \overline{\rho_j},\qquad
1-\rho_j,\qquad 1-\overline{\rho_j}.
\tag{27}
$$

Conjugation and reflection each permute the $4m$ indices. All entries lie in the open strip and none is on the critical line. Their transforms are $Rv_j$, $R\overline{v_j}$ and the reciprocals of these two numbers. If $m\nmid n$, the geometric sum gives

$$
\sum_{j=0}^{m-1}(Rv_j)^n
=(Rs)^n\frac{1-\eta^{mn}}{1-\eta^n}=0.
\tag{28}
$$

Complex conjugation gives the second vanishing sum. Replacing $R$ by $R^{-1}$ and using $v_j^{-1}=\overline{v_j}$ gives the other two. Thus $L_n=4m$ whenever $m\nmid n$, in particular at every valid $P(k)$. Thus failure of (2) contradicts condition 3. This proves the remaining implication. $\square$

For $P(X)=X^2+1$ take $m=3$, since squares modulo three are zero or one. The choice $R=9/8$ works in (26). Indeed

$$
\mathrm{Re}\bigl((1-Rv_j)^{-1}\bigr)
=\frac{1-R\mathrm{Re}(v_j)}{|1-Rv_j|^2},
\qquad
R\max_j \mathrm{Re}(v_j)=\frac{9\sqrt3}{16}<1.
$$

Figure 1 shows the resulting twelve points. At every order $k^2+1$ their Li sum is exactly $12$.

![Two rotated triangles and their reciprocal points mapped into the open critical strip](figures/polygon.png)

**Figure 1.** Numerical illustration of (26)–(27) for $m=3$, $R=9/8$ and $0\le j<3$. The outer triangles give the six points left of the line. Their reciprocals give the six on the right. The horizontal segments pair $\rho$ with $1-\overline\rho$. The scales of the two axes differ in the right panel. The vanishing in (28) is proved algebraically and verified in Lean.

The construction of (26)–(27) also makes sense at $m=1$. Then $v_0=i$, the two outer transforms are $Ri$ and $-Ri$, and the other two have modulus $R^{-1}$. For any $R>1$ the first pair has real part $1/(1+R^2)$ in the $\rho$-plane. Its reflections have real part $R^2/(1+R^2)$. Here $M=R$ and $D=2$. Thus (25) holds at every order, although (6) holds for every intersective polynomial.

## 7. The zeta function and Li's normalization

We now identify the sign in (23) and the index shift in (1) directly from the completed zeta function. Put

$$
X(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad H(s)=\frac{X'(s)}{X(s)}.
\tag{29}
$$

We use the Laurent expansion, product and functional equation in Apostol [11, (25.2.4), (25.2.12), (25.4.3)–(25.4.4) and §25.10(i)]. His $\xi$ is $X/2$. The function $X$ is entire, $X(1-s)=X(s)$ and $X(1)=X(0)=1$, since the residue of $\zeta$ at one is one and $\Gamma(1/2)=\sqrt\pi$. Its zeros are precisely the nontrivial zeros of $\zeta$. They lie in $0<\mathrm{Re}(s)<1$ and are infinite in number. The functional equation and conjugation symmetry preserve the orders of the zeros.

### 7.1. Summability over the zeros

For $\sigma=\mathrm{Re}(s)>1$ integration of the step function $\lfloor t\rfloor$ gives

$$
\zeta(s)=s\int_1^\infty \lfloor t\rfloor t^{-s-1}dt
=\frac{s}{s-1}-s\int_1^\infty (t-\lfloor t\rfloor)t^{-s-1}dt.
$$

Indeed the contribution of the step at $n$ is $s\int_n^\infty t^{-s-1}dt=n^{-s}$. The last integral converges locally uniformly for $\sigma>0$ and has modulus at most $1/\sigma$. Thus $|(s-1)\zeta(s)|\le |s|+2|s||s-1|$ on $\sigma\ge1/2$, with the removable value understood.

If $|s|\le T$ and $\sigma\ge1/2$, split the integral for $\Gamma(s/2)$ at one. On $(0,1)$ its integrand has modulus at most $t^{-3/4}$. On $[1,\infty)$ the bound is $e^{-t}t^{\lceil T/2\rceil}$. Hence $|\Gamma(s/2)|\le4+\lceil T/2\rceil!$. Using $k!\le k^k$ and reflecting the other half of the disk into $|1-s|\le T+1$, (29) yields

$$
\log\max_{|s|\le T}|X(s)|=O(T\log(2T))\qquad(T\ge2).
$$

For each zero with $|\rho|\le T$, multiply $X(s)$ by the factor $((2T)^2-\overline\rho s)/(2T(s-\rho))$, once per multiplicity. There are finitely many such zeros by analyticity. The poles cancel, each factor has modulus one on $|s|=2T$, and its modulus at zero is at least two. The maximum modulus principle therefore gives

$$
(\log 2)\mathop{\mathrm{card}}\lbrace\rho:|\rho|\le T\rbrace
\le\log\max_{|s|=2T}|X(s)|=O(T\log(2T)).
$$

The contribution of $2^j<|\rho|\le2^{j+1}$ to the inverse-square sum is $O((j+1)2^{-j})$ for $j\ge1$. The remaining zeros form a finite set omitting zero. Thus

$$
\sum_\rho |\rho|^{-2}<\infty.
\tag{30}
$$

Since $0<\mathrm{Re}(1/\rho)=\mathrm{Re}(\rho)/|\rho|^2<|\rho|^{-2}$, condition (11) follows. This proves absolute convergence in (1). For a symmetric cutoff $|\mathrm{Im}(\rho)|\le T$, the zeros are finite in number and conjugation cancels the imaginary parts of the complex sum. Its limit is therefore (1).

### 7.2. The generating function

The product of Apostol [11, (25.2.12)] for $\zeta(s)$ has prefactor

$$
\frac{(2\pi)^s e^{-s-\gamma s/2}}{2(s-1)\Gamma(1+s/2)},
$$

where $\gamma$ is Euler's constant. Multiplication by $s(s-1)\pi^{-s/2}\Gamma(s/2)$ cancels the rational and gamma factors since $\Gamma(1+s/2)=(s/2)\Gamma(s/2)$. We obtain

$$
X(s)=e^{Bs}\prod_\rho(1-s/\rho)e^{s/\rho},
\qquad B=\tfrac12\log(4\pi)-1-\gamma/2.
$$

On a compact set avoiding the zeros, for sufficiently large $|\rho|$ we have $|s/\rho|\le1/2$. The tail logarithm $\log(1-s/\rho)+s/\rho$ is bounded in modulus by $2|s/\rho|^2$. Its derivative is $1/(s-\rho)+1/\rho=s/(\rho(s-\rho))$, of modulus at most $2|s|/|\rho|^2$. Equation (30) justifies termwise differentiation. Subtract the expansion of $H(1-s)$ from that of $H(s)$. The constants and the convergence terms $1/\rho$ cancel, while $H(1-s)=-H(s)$. This gives the paired expansion

$$
H(s)=\frac12\sum_\rho\left(\frac1{s-\rho}+\frac1{s-(1-\rho)}\right).
\tag{31}
$$

Set $s=(1-z)^{-1}$ and $G(z)=s^2H(s)$. For $w=w(\rho)$, the identities $w^{-1}=-\rho/(1-\rho)$ and $s-\rho=(1-\rho+\rho z)/(1-z)$ give

$$
\frac{s^2}{s-\rho}=
\frac1{(1-z)(1-\rho+\rho z)}
=\frac1{1-z}-\frac{w^{-1}}{1-w^{-1}z}.
\tag{32}
$$

Replacing $\rho$ by $1-\rho$ interchanges $w$ and $w^{-1}$. By (11) choose $A\ge2$ bounding every $|w|$ and, by reflection, every $|w^{-1}|$. For $|z|<1/(2A^2)$ all geometric expansions in (32) converge. Also $s$ cannot be a zero, as that would require $z=w(\rho)$ with $|z|\ge1/A$.

In the half-sum of the two fractions multiplied by $s^2$, the coefficient of $z^n$ is

$$
p_n(\rho)=\tfrac12(2-w^{n+1}-w^{-n-1})
=\tfrac12(1-w^{n+1})(1-w^{-n-1}).
\tag{33}
$$

This factorization gives a short convergence argument in place of the nested sums of Hense [3, Theorem 4.1, (31)–(33)]. Apply the geometric bound used in Lemma 4 to each factor. Since $|1-w|=|\rho|^{-1}$ and $|1-w^{-1}|=|w^{-1}||1-w|\le A|\rho|^{-1}$, the result is

$$
|p_n(\rho)|\le
\frac{A^{n+1}}{2(A-1)|\rho|}\cdot
\frac{A^{n+2}}{(A-1)|\rho|}
=\frac{A^3}{2(A-1)^2}\frac{(A^2)^n}{|\rho|^2}.
\tag{34}
$$

The double sum of $|p_n(\rho)z^n|$ is finite by (30) and $A^2|z|<1/2$. Conjugation makes the sum over $\rho$ of $p_n(\rho)$ real. Reflection permutes the zeros, so the real parts of the two powers in (33) give the same total after subtraction from one. Thus (31)–(34) imply

$$
G(z)=\sum_{n\ge0}\lambda_{n+1}z^n,\qquad
\lambda_{n+1}=\frac{G^{(n)}(0)}{n!}.
\tag{35}
$$

To return to the derivative at one, write $D_s$ and $D_z$ for differentiation in the indicated variable. For any function $f$ analytic near $s=(1-z)^{-1}$ and any $m\ge1$ we have

$$
D_z^m f(s)=s^{m+1}D_s^m\bigl(s^{m-1}f(s)\bigr).
$$

For $m=1$ the chain rule gives $D_z=s^2D_s$. If the formula holds for $m$, put $g(s)=s^{m-1}f(s)$ and differentiate once more. This gives

$$
\begin{aligned}
D_z^{m+1}f(s)
&=s^{m+2}\bigl((m+1)D_s^m g(s)+s D_s^{m+1}g(s)\bigr)\\
&=s^{m+2}D_s^{m+1}\bigl(sg(s)\bigr).
\end{aligned}
$$

The last equality is the product rule, since at most one derivative can fall on $s$. This proves the formula by induction. Now $X(1)=1$ gives an analytic logarithm near one. With $f=\log X$ we have $D_z f(s)=G(z)$. At $z=0$ the factor $s^{m+1}$ equals one. Taking $n=m-1$ in (35) gives

$$
\lambda_m=\frac{1}{(m-1)!}
\left.\frac{d^m}{ds^m}\bigl(s^{m-1}\log X(s)\bigr)\right|_{s=1}.
\tag{36}
$$

This is the normalization of Li [1, (1.1)]. Changing the logarithm by a constant adds a polynomial of degree at most $m-1$ before differentiation and leaves (36) unchanged.

### 7.3. Strict positivity and the converse

**Proof of Theorem 1.** The zeta zeros satisfy (7) by (30) and the strip bound. Reflection gives (8). If RH fails, Theorem 2 gives the maximum, block counts and limits in Theorem 1. Under RH all $|w(\rho)|=1$. At fixed $n\ge1$ every term in (1) is nonnegative, and equality of a term requires $w(\rho)^n=1$. There are only $n$ such roots of unity, and the map $\rho\mapsto1-1/\rho$ is injective on nonzero points. The infinitely many distinct zeros therefore supply a strictly positive term. This gives strict positivity at every positive order and proves (3). $\square$

## 8. Lean verification

### 8.1. Formal statements

The [Lean 4.36.0 package](../lean/PolynomialLiCriterion.lean) uses the multiplicity index of the PaperLib contributors [12, HadamardZeta.lean, lines 499–515]. A zero of order $m$ occurs once for each member of a set of size $m$. The strip bounds, the permutations of this index, (30), (31) and unbounded positive ordinates are proved by the PaperLib contributors [12, HadamardZeta.lean, lines 583–719 and 1453–1458, and ZetaZeroOrdinates.lean, line 325].

The Mathlib Community [13, RiemannZeta.lean, lines 85–90 and 154–161] writes the completed zeta function as $\pi^{-s/2}\Gamma(s/2)\zeta(s)=\Lambda_0(s)-1/s-1/(1-s)$ with $\Lambda_0$ entire. Hence $X(s)=s(s-1)\Lambda_0(s)+1$ in (29), as in the proof of the PaperLib contributors [12, HadamardZeta.lean, lines 423–425]. Lean verifies both (35) and (36). The proof of (36) is `liCoeff_eq_derivative_at_one`.

Morley-Smith [14, Derivative.lean, lines 697–800] formalizes the real part of the derivative formula for a wider class of entire functions using a sum of derivatives at one. Here the local change of variable gives the complex identity directly from (35).

The [statement checks](../lean/checks/Statements.lean) expand the definitions in fifteen separate comparisons. The predicate for RH quantifies over zeros of the Riemann zeta function with the negative even integers and the argument $1$ excluded. The function `index` sends $P(k)\le0$ to zero. A positivity guard excludes such indices in the sign and counting statements. Since $P(k)$ tends to infinity, this convention has no effect on either limit in (6).

In the namespace `PolynomialLi`, the square test is `square_criterion`. For $P(0)=0$ the main results are `polynomial_li_criterion`, `polynomial_failure` and `polynomial_limits`. Under the more general hypothesis (2) they are `modular_criterion` and `modular_failure`. The latter fixes $M$ and the full finite set $F$ before quantifying over $P$. The gap conclusion and `BoundedGaps.blocks` give (5).

The theorem `density_of_blocks` gives (24) for the same block length. For Theorem 2, `universal_iff_modular` treats reflected multisets and `finiteTest_iff_modular` treats the finite class in the open strip. The proof of Theorem 3 is `Dominant.cluster_iff`. The finite obstruction and the strict endpoint example are also formalized.

### 8.2. The modular step in Lean

Lemma 5 uses the ultrafilter operations and the compact semigroup theorem of the Mathlib Community [13, Hindman.lean, lines 54–82, and Semigroup.lean, lines 28–93]. For a polynomial satisfying (2), the Lean proof obtains the first visit in Lemma 6 by the difference theorem of the PaperLib contributors [12, IntersectivePolynomial.lean, lines 757–914]. This gives a second proof valid in any compact Hausdorff group.

Let $O$ be open with $1\in O\subseteq U$. Choose an identity neighborhood $V$ with $VV^{-1}\subseteq O$ by continuity of division. Put $T=\lbrace j\in\mathbb Z:z^j\in V\rbrace$. Apply Lemma 5 to $Q(X)=X$ at zero and partition the positive integers into blocks as in Section 5. For some $B\ge1$ there are at least $t$ members of $T$ in $(0,tB]$ for every $t\ge1$. Consequently

$$
\limsup_{N\to\infty}\frac{\mathop{\mathrm{card}}(T\cap[-N,N])}{2N+1}
\ge \limsup_{t\to\infty}\frac{t}{2tB+1}
\ge\frac1{2B+1}>0.
$$

This is the positive symmetric upper density required by the difference theorem. Since $P$ has positive degree and satisfies (2), there are $s,t\in T$ and $j\in\mathbb Z$ with $s-t=P(j)\ne0$. Thus $z^{P(j)}=z^s(z^t)^{-1}\in O$. Lemma 5 at this $j$ gives the bounded gaps. For (10) the PaperLib contributors [12, IntersectivePolynomial.lean, line 1203] prove minimal intersectivity.

### 8.3. Axioms and replay

A fresh build and a separate elaboration checked 23 local modules with zero placeholders. The [complete output](../lean/checks/Axioms.txt) of `#print axioms` covers 149 named public declarations. Two definitions use no axioms. Of the others, 145 use exactly `propext`, `Classical.choice` and `Quot.sound`. Here are the entries for eight main results and both additional corollaries.

```text
'PolynomialLi.universal_iff_modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.polynomial_li_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.polynomial_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.polynomial_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.modular_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.Dominant.cluster_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.liCoeff_eq_derivative_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.density_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolynomialLi.Unconditional.polynomial_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]
'PolynomialLi.Unconditional.polynomial_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]
```

Only the last two entries instantiate the RH declaration of the PaperLib contributors [12, RiemannHypothesis.lean, line 183]. Its private axiom has type `RiemannHypothesis`. The equivalences are proved without assuming RH or its negation. The positivity and failure theorems take RH and its negation, respectively, as explicit hypotheses. The [kernel replay](../lean/checks/Replay.lean) followed the dependencies of the types and proofs, checked 72,791 declarations from an empty kernel at trust level zero and compared their types with the originals.

**AI assistance.** Peter Hense is the sole human author and takes responsibility for the mathematics, formalization and exposition. AI coding agents assisted with the proofs, code, literature search and manuscript. The Lean 4.36.0 kernel independently checked the formal proofs. The `#print axioms` output identifies both corollaries that use the RH axiom.

**License.** © 2026 Peter Hense. [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## References

[1] Xian-Jin Li. [The positivity of a sequence of numbers and the Riemann hypothesis](https://doi.org/10.1006/jnth.1997.2137). Journal of Number Theory 65 (1997), no. 2, 325–333.

[2] Enrico Bombieri and Jeffrey C. Lagarias. [Complements to Li's criterion for the Riemann hypothesis](https://doi.org/10.1006/jnth.1999.2392). Journal of Number Theory 77 (1999), no. 2, 274–287. [Authors' copy](https://websites.umich.edu/~lagarias/doc/bombieri.pdf).

[3] Peter Hense. [The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4](https://doi.org/10.5281/zenodo.25693988). Preprint, 2026-12-27. [aiXiv:2612.11472](https://aixiv.online/abs/2612.11472). [Lean source](https://github.com/phense/published-papers/blob/4db1a80729ee85951ea8ab1a1013e68970f2a22b/mathematics/number-theory/mertens-farey-li/lean/MertensFareyLi/LiCriterion.lean).

[4] André Voros. [Sharpenings of Li's criterion for the Riemann hypothesis](https://doi.org/10.1007/s11040-005-9002-8). Mathematical Physics, Analysis and Geometry 9 (2006), no. 1, 53–63. [arXiv:math/0506326v2](https://arxiv.org/abs/math/0506326v2).

[5] Jeffrey C. Lagarias. [Li coefficients for automorphic L-functions](https://doi.org/10.5802/aif.2311). Annales de l'Institut Fourier 57 (2007), no. 5, 1689–1740. [arXiv:math/0404394v4](https://arxiv.org/abs/math/0404394v4).

[6] kenan.works. [False RH cannot hide inside a long nonnegative Li block](https://kenan.works/posts/false-rh-cannot-hide-in-a-sparse-sign-set/). Research note, 2026-07-23.

[7] Daniel Berend and Yuri Bilu. [Polynomials with roots modulo every integer](https://doi.org/10.1090/S0002-9939-96-03210-8). Proceedings of the American Mathematical Society 124 (1996), no. 6, 1663–1671.

[8] Vitaly Bergelson, Neil Hindman and Dona Strauss. [Strongly central sets and sets of polynomial returns mod 1](https://doi.org/10.1090/S0002-9939-2011-11129-8). Proceedings of the American Mathematical Society 140 (2012), no. 8, 2671–2686. [Authors' copy](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf).

[9] Christian Schnell. [Idempotent ultrafilters and polynomial recurrence](https://arxiv.org/abs/0711.0484v2). arXiv:0711.0484v2, 2007-11-05.

[10] Vitaly Bergelson, Alexander Leibman and Emmanuel Lesigne. [Intersective polynomials and the polynomial Szemerédi theorem](https://doi.org/10.1016/j.aim.2008.05.008). Advances in Mathematics 219 (2008), no. 1, 369–388. [arXiv:0710.4862v1](https://arxiv.org/abs/0710.4862v1).

[11] Tom M. Apostol. [Zeta and related functions](https://dlmf.nist.gov/25). NIST Digital Library of Mathematical Functions, Chapter 25, release 1.2.9, 2026-12-15.

[12] PaperLib contributors. [Formal Papers & PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2). Lean 4 library, revision `5db6070952aefa02768874818dcfe51087ffacb2`, 2026.

[13] Mathlib Community. [Mathlib for Lean 4](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 2026.

[14] Richard Morley-Smith. [Xian-Jin Li's 1997 derivative formula for Li coefficients](https://github.com/rmorleysmith/morley-smith-formal/blob/21c1421f9590b6decc279672b8828167724ca68d/tau-track/TauTrack/LiCriterionGRH/Derivative.lean). Lean 4 formalization, revision `21c1421f9590b6decc279672b8828167724ca68d`, 2026-12-10.
