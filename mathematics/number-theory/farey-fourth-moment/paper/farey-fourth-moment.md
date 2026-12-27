# The Fourth Moment of Farey Discrepancy

**Peter Hense**

2026-12-27 · [PDF](farey-fourth-moment.pdf) · [Lean 4](../lean/FareyFourthMoment.lean)

## Abstract

Let $D_N(x)$ be the counting error for the positive Farey fractions of order $N$. Under the Riemann hypothesis, the measures $N^{-3}D_N(x)^4 dx$ on the circle converge weakly to a purely atomic measure. Each reduced fraction of denominator $q$ receives mass $2I/q^5$, where $I$ is the integral of the fourth power of the one-sided Farey profile. The total mass tends to $2I\zeta(4)/\zeta(5)$. We estimate the relative mass of each peak uniformly for $q\le N^{1/16}$. For every $0<p<1/2$ the error against the atomic limit is $O_p(N^{-p})$ uniformly over the bounded Lipschitz unit ball. A sum of rescaled profiles retains the widths of the peaks and approximates the measure in total variation at the same rate. A weaker hypothesis on dyadic maxima of the Mertens function $M$ suffices for convergence. Conversely, the sharp upper bound for the total mass implies the spatial limit and forces $M(N)=o(N^{3/4})$.

**MSC 2020** 11B57, 11K38, 11M26, 68V20

**Keywords** Farey fractions, discrepancy, Mertens function, weak convergence, Lean 4

## 1. Where the fourth moment lies

For an integer $N\ge1$, list the reduced fractions in $[0,1]$ with denominator at most $N$ in increasing order. With $\varphi$ denoting Euler's totient, the list is

$$
0=r_0<r_1<\cdots<r_{A_N}=1,\qquad
A_N=\sum_{m\le N}\varphi(m).
$$

We count a positive fraction at its own position and exclude zero. In the convention of Hense [1, §3], put

$$
D_N(x)=\mathrm{card}\lbrace 1\le i\le A_N:r_i\le x\rbrace-A_Nx,\qquad
U_N(x)=D_N(x)/N,\qquad 0\le x\le1.
\tag{1}
$$

Write $\nu_N(g)=\int g d\nu_N$ for integration against the measure

$$
d\nu_N(x)=N^{-3}D_N(x)^4 dx=N U_N(x)^4 dx,\qquad T_N=\nu_N(1).
$$

On the first gap $0<x<1/N$ we have $D_N(x)=-A_N x$. Hence

$$
\nu_N([0,1/N])=\frac15\left(\frac{A_N}{N^2}\right)^4
\longrightarrow \frac15\left(\frac{3}{\pi^2}\right)^4.
$$

Even this first interval carries a positive amount of mass as its length tends to zero. Near a fixed reduced fraction $a/q$ we will find $|U_N|$ of order $1/q$ on an interval of length comparable to $1/(qN)$. These scales predict a mass of order $q^{-5}$ for the peak. The problem is to account for every denominator and to bound the mass between the peaks.

### 1.1. The spatial limit

Let $\mathcal R_q$ be the set of integers $0\le a<q$ with $\gcd(a,q)=1$, so $\mathcal R_1$ consists of zero. Put $F(0)=0$ and, for $t>0$, set

$$
F(t)=\sum_{m\le t}\varphi(m)\left(\frac1m-\frac1t\right)-\frac{3t}{\pi^2},
\qquad I=\int_0^\infty F(t)^4 dt.
\tag{2}
$$

All arithmetic sums with no lower limit start at one. We use $I$ as a finite constant only under hypotheses that imply its finiteness.

**Theorem 1 (Spatial limit and rate).** Assume the Riemann hypothesis (RH). Then $0<I<\infty$. On the circle $\mathbb R/\mathbb Z$ the pushforwards of $\nu_N$ converge weakly to

$$
\Lambda_{\mathrm{circ}}=
2I\sum_{q\ge1}\frac{1}{q^5}\sum_{a\in\mathcal R_q}\delta_{a/q}.
\tag{3}
$$

On $[0,1]$ the weak limit is

$$
\Lambda=I(\delta_0+\delta_1)
+2I\sum_{q\ge2}\frac{1}{q^5}\sum_{a\in\mathcal R_q}\delta_{a/q}.
\tag{4}
$$

In particular,

$$
T_N\longrightarrow C_4=2I\frac{\zeta(4)}{\zeta(5)}.
\tag{5}
$$

For every $0<p<1/2$ we have

$$
\sup_g|\nu_N(g)-\Lambda(g)|\ll_p N^{-p},
\tag{6}
$$

where the supremum is over real functions on $[0,1]$ with $|g|\le1$ and $|g(x)-g(z)|\le |x-z|$. The same bound holds on the circle with its usual distance.

For the circle each class has one representative in $[0,1)$. The two endpoint masses in (4) combine into a single atom at zero in (3). Its share of the total mass is $\zeta(5)/\zeta(4)$. Figure 1 shows what remains visible in the interior.

![Cumulative fourth mass in the interior and a magnified view of the jump at one half](figures/interior-mass.png)

*Figure 1. Numerical values of $`100\nu_N([0,x])/T_N`$ at orders 512 and 2048. The step function uses (4) through denominator 200, divided by its own total and expressed as a percentage. The mesh is $`10^{-4}`$ on $`[0.1,0.9]`$ and $`5\cdot10^{-6}`$ near $`1/2`$. The two rises on either side of $`1/2`$ merge into a single jump in the limit. Weak convergence makes no prediction for the cumulative function at the jump itself.*

### 1.2. Moving intervals

For $H=N^{1/16}$ take all reduced centers $a/q$ in $[0,1]$ with $q\le H$. At each center take the open half intervals

$$
x=\frac aq+\sigma\frac{t}{qN},\qquad 0<t<H,\qquad \sigma\in\lbrace-1,1\rbrace,
\tag{7}
$$

keeping only the inward side at 0 and 1. Call these intervals cells and write $\mathcal A_N$ for their union. For a cell $J$, let $q_J$ be its denominator.

**Theorem 2 (Mass of a moving cell).** Under RH,

$$
\sup_J\left|q_J^5\nu_N(J)-I\right|\longrightarrow0.
\tag{8}
$$

For any selection $\mathcal S_N$ of the cells, uniformly over the selection,

$$
\nu_N\left(\bigcup_{J\in\mathcal S_N}J\right)
=I\sum_{J\in\mathcal S_N}q_J^{-5}+o(1).
\tag{9}
$$

If $\mathcal A_N(Q)$ denotes the union of the cells with $q_J\le Q$, then for each fixed integer $Q\ge1$,

$$
\lim_{N\to\infty}\nu_N([0,1]\setminus\mathcal A_N(Q))
=2I\sum_{q>Q}\frac{\varphi(q)}{q^5}
\quad\text{lies in}\quad\left(0,\frac{2I}{3Q^3}\right].
\tag{10}
$$

In particular every fixed finite list of rational peaks misses positive mass. For a finite set $P$ of reduced points on the circle, removing the cells on both sides of each point leaves limiting mass $C_4-2I\sum_{a/q\in P}q^{-5}$ by (5) and (9). Statement (8) controls even cells whose masses tend to zero. Theorem 7 gives the error in (8) under RH and treats arbitrary measurable subsets of the cells by retaining the shape of the profile.

### 1.3. A weaker hypothesis and a converse

Let $\mu$ be the Möbius function and $M(x)=\sum_{d\le x}\mu(d)$. Consider the condition

$$
\sum_{j\ge0} \rho_j^4<\infty,\qquad
\rho_j=2^{-3j/4}\max_{1\le m\le 2^{j+1}}|M(m)|.
\tag{11}
$$

For example, $M(m)\ll m^\theta$ with $0\le\theta<3/4$ gives $\rho_j\ll 2^{-j(3/4-\theta)}$.

**Theorem 3 (Cancellation and the total mass).** Condition (11) suffices for $0<I<\infty$, the weak limits (3) and (4), the total limit (5) and Theorem 2. Boundedness of $T_N$ alone implies $0<I<\infty$, (8), (9) and weak convergence of the restrictions $\nu_N|_{\mathcal A_N}$ to $\Lambda$.

Whenever $I<\infty$, the following four assertions are equivalent.

1. $\limsup_{N\to\infty}T_N\le C_4$.
2. $T_N\to C_4$.
3. $\nu_N$ converges weakly to (4) on the interval.
4. The pushforwards of $\nu_N$ converge weakly to (3) on the circle.

Each assertion implies $M(N)=o(N^{3/4})$.

The equivalence uses the first Fourier coefficient of $D_N$. A bound on $T_N$ controls this coefficient and hence $M(N)$. The resulting estimate for $M$ locates the mass on $\mathcal A_N$. Any excess in the total must come from the complement.

### 1.4. Relation to earlier work

Dress [2, pp. 345–348 and Propositions 1–6] describes the oscillations beside fractions of small denominator and uses major and minor arcs to determine the absolute discrepancy. His counting error has sign opposite to (1). The scaling function in (2) also has a precedent. Kunik [3, Theorem 2.2], as restated by Kunik [4, pp. 3–4, (1.4) and the limit following (1.5)], uses a periodic function $\Phi_N$ and an odd function $h$. Counting zero in his interval gives

$$
\Phi_N(x)=\frac{D_N(x)+1/2}{N},\qquad
h(t)=\frac{3t}{\pi^2}+\frac1t\sum_{m\le t}\varphi(m)
-\sum_{m\le t}\frac{\varphi(m)}m=-F(t)\quad(t>0).
$$

For each fixed reduced $a/q$, Kunik proves that $-q\Phi_N(a/q+t/(qN))$ tends to $h(t)$ uniformly on each fixed compact interval of $t$. For the integral of the fourth power we control the accumulated error as the denominator cutoff and the windows grow. A separate estimate bounds the mass of their complement.

Park [5, Lemma 2.1, §§3–4 and Theorem 7.3] studies the quadratic discrepancy, a Gaussian smoothing of an associated arithmetic sum and sparse sampling in the order. His Theorem 7.3 gives an asymptotic in natural density for the sum of squared rank deviations under RH, simplicity of the nontrivial zeros and his condition (7.6). Here the fourth power is taken in the spatial variable at each order. Sections 2 through 6 use RH only through an estimate for $M$. The total variation bound in Section 7 also uses the growth of the reciprocal of zeta in a half-plane.

Kaczorowski and Wiertelak [6, (1.9), (1.11)–(1.12) and Theorem 1.7] split the remainder in the summatory totient into an arithmetic and an analytic part. Write $E(t)=\sum_{m\le t}\varphi(m)-3t^2/\pi^2$ for $t\ge1$. Expanding the fractional part in their function $f$ gives

$$
f(t)=-\sum_{d\ge1}\frac{\mu(d)}d\lbrace t/d\rbrace
=\sum_{m\le t}\sum_{d\mid m}\frac{\mu(d)}d-\frac{t}{\zeta(2)}
=\sum_{m\le t}\frac{\varphi(m)}m-\frac{6t}{\pi^2}.
$$

The floor terms stop at $d\le t$ and the remaining series converges absolutely. The divisor identity follows by multiplying $1-1/\ell$ over the primes $\ell$ dividing $m$. Thus their analytic part is $E^{\mathrm{AN}}(t)=E(t)-tf(t)=-tF(t)$. They prove that $E^{\mathrm{AN}}(t)\ll_\epsilon t^{1/2+\epsilon}$ for every $\epsilon>0$ is equivalent to RH. In Section 7 we recover the forward estimate by a finite sum argument that also bounds $D_N(a/q)$ uniformly in $q$.

## 2. Rotations and the quadratic estimate

We give the arithmetic calculations in the normalization of (1). For $s>1$, let $\zeta(s)=\sum_{m\ge1}m^{-s}$. We use $\zeta(2)=\pi^2/6$ and $\zeta(4)=\pi^4/90$. For example, on $[-\pi,\pi]$ the sine coefficients of $x$ are $2(-1)^{k+1}/k$ and the nonconstant cosine coefficients of $x^2$ are $4(-1)^k/k^2$, by integration by parts. Parseval gives $\pi^2/3=2\zeta(2)$ and $\pi^4/5=(\pi^2/3)^2+8\zeta(4)$.

### 2.1. The input from RH

Under RH we use the bound of Littlewood [7, (3′)–(4)] in the form

$$
|M(m)|\ll_\eta m^{1/2+\eta}
\qquad (m\ge1, \eta>0).
\tag{12}
$$

Under RH the series $\sum_{d\ge1}\mu(d)d^{-s}$ converges at $s=1/2+\eta$. Its partial sums $B(k)$ are bounded there, so

$$
M(m)=m^s B(m)-\sum_{k<m} B(k)((k+1)^s-k^s).
$$

The positive differences sum to $m^s-1$, giving (12). We use both the fixed exponent $3/5$ and exponents arbitrarily close to $1/2$.

### 2.2. The counting formula and its tail

Write $b(z)=\lbrace z\rbrace-1/2$, where $\lbrace z\rbrace=z-\lfloor z\rfloor$, and let $S_m(x)=\sum_{k\le m} b(kx)$. To count the reduced pairs $1\le r\le sx$, $1\le s\le N$, insert $\sum_{d\mid\gcd(r,s)}\mu(d)$. Dividing both entries by $d$ gives

$$
\mathrm{card}\lbrace i\ge1:r_i\le x\rbrace
=\sum_{d\le N}\mu(d)\sum_{k\le N/d}\lfloor kx\rfloor .
$$

At $x=1$ the inner sum is $(m^2+m)/2$ for $m=\lfloor N/d\rfloor$. Replacing $m$ by $N/d$ costs $O(N/d)$ in each term. Since $\sum_d\mu(d)/d^2=1/\zeta(2)$ and $\sum_{d>N}d^{-2}\le1/N$, we get

$$
A_N=\frac{N^2}{2\zeta(2)}+O(N\log(2N))
=\frac{3N^2}{\pi^2}+O(N\log(2N)).
\tag{13}
$$

Subtracting $xA_N$ leaves the negative sum of the fractional parts. Also $\sum_{d\le N}\mu(d)\lfloor N/d\rfloor=\sum_{k\le N}\sum_{d\mid k}\mu(d)=1$. Thus

$$
\begin{aligned}
D_N(x)+\tfrac12
&=-\sum_{d\le N}\mu(d)S_{\lfloor N/d\rfloor}(x)\\
&=-\sum_{k\le N} M(N/k)b(kx).
\end{aligned}
\tag{14}
$$

In particular $\int_0^1D_N=-1/2$. Reflection permutes the full Farey set $\mathcal F_N=\lbrace r_0,\dots,r_{A_N}\rbrace$. Counting a point of overlap in the two closed intervals gives

$$
D_N(x)+D_N(1-x)=-1+\mathbf 1_{\mathcal F_N}(x).
\tag{15}
$$

This holds also at 0 and 1.

Let $P_{N,B}(x)=\sum_{d\le B}\mu(d)S_{\lfloor N/d\rfloor}(x)$ for a positive integer $B$. Suppose that $0<\alpha\le1$ and

$$
|M(m)|\le C m^{1-\alpha}\qquad (1\le m\le N),\qquad C\ge1.
$$

Exchanging the order of summation in the tail of (14) gives

$$
\begin{aligned}
|D_N(x)+\tfrac12+P_{N,B}(x)|
&\le \tfrac12\sum_{k\le N/B}|M(N/k)-M(B)|\\
&\le C N^{1-\alpha}\sum_{k\le N/B}k^{\alpha-1}
\le \frac C\alpha N B^{-\alpha}.
\end{aligned}
\tag{16}
$$

When $B>N$ the tail is empty. Otherwise $B\le N/k$ throughout. The final estimate follows by integration from zero. The choice $B=1$ and $|S_N|\le N/2$ give $|U_N|\le 1+C/\alpha$.

### 2.3. A sliding sum

**Lemma 4.** Let $a,q$ be coprime nonnegative integers, $q\ge1$, and $qx=a+y$ with $y\ge0$. For every integer $m\ge0$,

$$
|S_m(x)-q^{-1}S_m(y)|\le 2q+my.
\tag{17}
$$

**Proof.** For $u\le v$, floor monotonicity gives $b(v)\le b(u)+v-u$. Permutation of the residues modulo $q$ gives

$$
\sum_{j=0}^{q-1}b(z+ja/q)=b(qz).
\tag{18}
$$

Indeed, writing $qz=\lfloor qz\rfloor+w$, $0\le w<1$, the fractional parts on the left are $(j+w)/q$ in some order. Now $(k+j)x$ lies between $kx+ja/q$ and $kx+ja/q+y$. Apply the one-sided inequality at the two ends of this interval and sum over $j$. By (18),

$$
b((k+q)y)-qy\le\sum_{j=0}^{q-1}b((k+j)x)\le b(ky)+qy .
$$

Sum over $1\le k\le m$. Shifting a sum of $m$ terms of modulus at most $1/2$ by $j$ places costs at most $j$ from the two ends, also when $m<j$. Thus the middle sum differs from $qS_m(x)$ by at most $q(q-1)/2$. The lower bound has an additional shift of $q$ places. Dividing by $q$ proves (17). $\square$

For $x,y\in[0,1]$ as in Lemma 4, (16) and (17) yield

$$
\left|U_N(x)-\frac{U_N(y)}q\right|
\le\frac{2C}{\alpha}B^{-\alpha}
+\frac{2qB}N+y\sum_{d\le B}\frac1d+\frac1N.
\tag{19}
$$

Here $\sum_{d\le B}\lfloor N/d\rfloor\le N\sum_{d\le B}1/d$, and the constant terms in (14) cost at most $1/N$.

### 2.4. The second moment

We recall the calculation behind Hense [1, Theorems 3.1 and 3.3]. For $k,l\ge1$ the identity of Mikolás [8, p. 105, (24)] reads

$$
\int_0^1 b(kx)b(lx)dx=\frac{\gcd(k,l)^2}{12kl}.
\tag{20}
$$

To see this, write $k=du$, $l=dv$, $d=\gcd(k,l)$. Periodicity removes $d$. Substitute $x=(j+s)/(uv)$ on the $uv$ subintervals, with $0\le j<uv$ and $0\le s\le1$. The residues of $j$ modulo $u$ and $v$ run over all pairs. By (18) the sum of the products at fixed $s$ is $b(s)^2$. Division by $uv$ and integration give $1/(12uv)$.

Each $b(kx)$ has mean zero on the unit interval. Squaring (14) and using (20) gives

$$
\int_0^1 D_N^2 dx=\frac14+
\frac1{12}\sum_{k,l\le N}M(N/k)M(N/l)\frac{\gcd(k,l)^2}{kl}.
\tag{21}
$$

Using (12) with $\eta=\epsilon/2$, the absolute value of the sum is at most a constant times

$$
N^{1+\epsilon}
\sum_{d\ge1}d^{-1-\epsilon}
\left(\sum_{u\ge1}u^{-3/2-\epsilon/2}\right)^2 .
$$

Here we used $k=du$, $l=dv$ and dropped the coprimality condition after taking absolute values. Both series converge. Consequently under RH

$$
E_N:=N\int_0^1 U_N^2 dx=\frac1N\int_0^1 D_N^2 dx
\ll_\epsilon N^\epsilon\qquad(\epsilon>0).
\tag{22}
$$

## 3. From zero to all rational points

### 3.1. The complementary estimate

We assume RH throughout Section 3 except in the count by numerator. Fix the constant $C\ge1$ in $|M(m)|\le C m^{3/5}$. In (19) set $\alpha=2/5$ and $B=\lceil R^{2/3}\rceil$, where $1\le R\le N$. If $q\le N/R$ and $0\le y\le1/R$, the two terms involving $q$ and $y$ sum to at most $3B/R\le6R^{-1/3}$. Thus

$$
\left|U_N(x)-\frac{U_N(y)}q\right|\le12 C R^{-4/15}.
\tag{23}
$$

For $S\ge1$ with $S^2\le N$, remove the open cells (7) with $S$ in place of $H$ in both cutoffs. Take $x$ in the complement in $[0,1]$. There is a reduced fraction $a/q$ with

$$
1\le q\le\lfloor N/S\rfloor,\qquad
y=|qx-a|\le\frac{1}{\lfloor N/S\rfloor+1}<\frac SN.
$$

Among $0,x,\ldots,\lfloor N/S\rfloor x$ on the circle two cyclic neighbors have at most the average spacing. Subtraction and reduction give the claim, including the case of coincident points. Since $y<1$, $0\le a\le q$. If $qx<a$, replace $x$ by $1-x$ and $a$ by $q-a$. This costs at most $1/N$ in the absolute height by (15).

We can use (23) with $R=S$ since $S/N\le1/S$. Either $q>S$ or $y=0$. In the first case $|U_N(y)|/q\le4C/S$ by (16). In the second it is zero. We have proved the pointwise estimate

$$
|U_N(x)|\le 17C S^{-4/15}.
\tag{24}
$$

Since the cells are open, (24) also covers their centers and outer edges when the closures are disjoint apart from common centers. With $S=H$ it gives $|D_N(x)|\ll N^{59/60}$. In particular (22) with $\epsilon=1/60$ gives

$$
\nu_N([0,1]\setminus\mathcal A_N)
\le \sup_{x\notin\mathcal A_N}|U_N(x)|^2 E_N
\ll N^{-1/60}.
\tag{25}
$$

### 3.2. Counting by numerator

We can count near zero without RH. For $0<t\le N$, the positive fraction $m/s$ is at most $t/N$ precisely when $m\le t$ and $mN/t\le s\le N$, subject to coprimality. Each complete block of $m$ consecutive denominators contains $\varphi(m)$ choices. The incomplete block and the rounding of the lower end give an error at most $m+1$ from $\varphi(m)(N-mN/t)/m$. This estimate includes $m=t$ when $t$ is an integer. Divide the sum by $N$ and subtract $A_Nt/N^2$. By (13),

$$
U_N(t/N)=F(t)+O\left(\frac{(t+1)^2+t\log(2N)}N\right)
\quad(0\le t\le N).
\tag{26}
$$

At zero both sides of the approximation vanish. Each new summand in (2) starts at zero at its integer threshold. Thus $F$ is continuous and $U_N(t/N)\to F(t)$ for each fixed $t\ge0$.

For $t\ge2$ fix $S=t/2$ and let $N$ tend to infinity. The point $t/N$ lies outside all the cells used in (24) once $N>St+S$. For $a=0$ we have $qt>S$, while for $a\ge1$ and $q\le S$ we have $aN-qt>S$. Equations (24) and (26) give

$$
|F(t)|\ll t^{-4/15},\qquad \int_T^\infty F(t)^4 dt\ll T^{-1/15}
\quad(T\ge2).
\tag{27}
$$

In particular $I$ is finite. It is positive because $F(t)=-3t/\pi^2$ on $[0,1]$.

### 3.3. All cells together

Two distinct reduced fractions $a/q$ and $b/r$ have distance at least $1/(qr)$. For $q,r\le H$ the two radii sum to at most $2H^2/(Nqr)$. Thus the cells are disjoint once $2H^2<N$, including the two open sides at a common center. Their combined length in the measure $N dx$ is

$$
N|\mathcal A_N|=2H\sum_{q\le H}\frac{\varphi(q)}q\le2H^2.
\tag{28}
$$

On (7) define $W_N(x)=\sigma F(t)/q$. For the right side take $R=N/H=H^{15}$ and $y=t/N$ in (23), so the error is at most $12C H^{-4}$. Formula (26) costs $O(H^{-4})$ uniformly for $0\le t\le H$ since $N=H^{16}$. For the left side apply the right estimate at $(q-a)/q$ and use (15). We obtain, uniformly even up to the ends of each separate cell,

$$
U_N\left(\frac aq+\sigma\frac{t}{qN}\right)
=\sigma\frac{F(t)}q+O(H^{-4}).
\tag{29}
$$

Together with (28) this proves the joint fourth-norm estimate

$$
N\int_{\mathcal A_N}|U_N-W_N|^4 dx\ll H^{-14}.
\tag{30}
$$

The heights $U_N$ are bounded by (16), and $F$ is bounded by taking the limit in (26). The inequality $|u^4-v^4|\le4\max(|u|,|v|)^3|u-v|$ now gives

$$
N\int_{\mathcal A_N}|U_N^4-W_N^4|dx\ll H^{-2}.
\tag{31}
$$

The estimate for a single small peak is more precise. Multiply (29) by $q\le H$. Then $qU_N$ and $\sigma F$ are bounded and differ by $O(H^{-3})$. With $I_H=\int_0^H F^4 dt$ we get

$$
\left|q^5\nu_N(J)-I_H\right|
=\left|\int_0^H\left((qU_N(x(t)))^4-F(t)^4\right)dt\right|
\ll H^{-2}.
\tag{32}
$$

Here the change of variables contributes $N|dx|=dt/q$. Four powers of $q$ come from the height and the fifth from the width. Since $I_H\to I$, (32) proves (8).

## 4. Testing the limit and removing peaks

We isolate the part of the proof that also works with a weaker estimate on $M$. Suppose that $F$ is bounded, $I<\infty$ and that the signed error in (29) is $O(H^{-2-d})$ for some $d>0$. This includes the case $d=2$ just proved under RH. Multiplication by $q$ and integration as in (32) give

$$
\epsilon_N:=\sup_J\left|q_J^5\nu_N(J)-I\right|
\ll H^{-d}+\int_H^\infty F(t)^4 dt=o(1).
\tag{33}
$$

There are $2\varphi(q)$ cells for each $q\le H$. For $q=1$ the two centers are distinct endpoints. For $q\ge2$ there are two sides at each center. Consequently the error in (9) is bounded by

$$
\epsilon_N\sum_{J\in\mathcal S_N}q_J^{-5}
\le 2\epsilon_N\sum_{q\ge1}\frac{\varphi(q)}{q^5}
\le 2\epsilon_N\zeta(4).
\tag{34}
$$

The convergent series lets us test the entire family at once. Let $g$ be real and continuous on $[0,1]$ and let $\omega_g(h)$ denote its modulus of continuity at distance $h$. Write $c_J$ for the center of the cell $J$. Then

$$
\begin{aligned}
\left|\int_{\mathcal A_N} g d\nu_N-I\sum_J\frac{g(c_J)}{q_J^5}\right|
&\le \omega_g(H/N)\nu_N(\mathcal A_N)
+2\zeta(4)\lVert g\rVert_\infty\epsilon_N,\\
\nu_N(\mathcal A_N)&\le 2\zeta(4)(I+\epsilon_N).
\end{aligned}
\tag{35}
$$

Both errors tend to zero. The sum in (35), including its factor $I$, tends to

$$
I(g(0)+g(1))+2I\sum_{q\ge2}\frac1{q^5}\sum_{a\in\mathcal R_q}g(a/q)
=\Lambda(g).
\tag{36}
$$

Indeed the omitted terms have absolute sum at most $2I\lVert g\rVert_\infty\sum_{q>H}q^{-4}$. This proves convergence on the cells. Whenever the complementary mass tends to zero, the omitted integral is bounded by that mass times $\lVert g\rVert_\infty$. Under RH, (25) therefore proves (4). A continuous circle test lifts to one with $g(0)=g(1)$. The endpoint terms in (36) add to $2Ig(0)$, giving (3).

To compute the total, group the integers $1,\ldots,n$ according to their gcd with $n$. This gives $\sum_{q\mid n}\varphi(q)=n$. Multiplying by $n^{-5}$ and summing yields

$$
\zeta(5)\sum_{q\ge1}\frac{\varphi(q)}{q^5}
=\sum_{n\ge1}\frac{n}{n^5}=\zeta(4).
\tag{37}
$$

Taking $g=1$ proves (5). For any fixed integer $Q\ge1$, eventually $H\ge Q$. Subtract (9) for the cells with $q\le Q$ from (5). Every term of the resulting tail is positive, and $\sum_{q>Q}q^{-4}\le\int_Q^\infty u^{-4}du=1/(3Q^3)$. This proves (10) and finishes Theorem 2. In Section 6 we obtain the rate in Theorem 1 by comparing two orders.

## 5. What follows from the total mass

### 5.1. Bounded mass locates the peaks

We now dispense with RH. Suppose first that $T_N$ is bounded. For large $N$ the unconditional error in (26) is $O(H^{-4})$ on $[0,H]$. Thus

$$
\int_0^H F(t)^4 dt
\le 8\int_0^H U_N(t/N)^4 dt+O(H^{-15})
\le 8T_N+O(H^{-15}).
\tag{38}
$$

The first integral on the right is $\nu_N([0,H/N])$. Since $H$ tends to infinity, monotonicity gives $I<\infty$. The first gap gives $I>0$.

For $e(x)=\exp(2\pi i x)$ the primitive sum at denominator $q$ is

$$
\sum_{a\in\mathcal R_q}e(a/q)
=\sum_{d\mid q}\mu(d)\sum_{0\le j<q/d}e(j/(q/d))=\mu(q).
\tag{39}
$$

Only $d=q$ survives the geometric sum. For $q=1$ the term $e(0)$ equals $e(1)$. Integrating each indicator in (1) gives $(1-e(r_i))/(2\pi i)$, and $\int_0^1 x e(x)dx=1/(2\pi i)$. Hence

$$
\int_0^1 D_N(x)e(x)dx=-\frac{M(N)}{2\pi i}.
\tag{40}
$$

Put $z_N=|D_N|/N^{3/4}$. Then $\int_0^1 z_N^4 dx=T_N$. The bound $z_N\le1+z_N^4$ implies

$$
|M(N)|\le 2\pi N^{3/4}(1+T_N).
\tag{41}
$$

In particular (16) and (19) hold with $\alpha=1/4$ and a fixed $C$. Both $U_N$ and, by (26), $F$ are bounded. For $B=\lceil H^{12}\rceil$, $q\le H$ and $0\le y\le H/N$, the terms on the right of (19) satisfy

$$
B^{-1/4}\le H^{-3},\qquad
\frac{2qB}N+y\sum_{d\le B}\frac1d\le\frac{3HB}N\le6H^{-3}.
$$

Combining (26) and (15) with this estimate proves (29) with error $O(H^{-3})$. Section 4 with $d=1$ gives (8), (9) and the weak limit on $\mathcal A_N$. In particular $\nu_N(\mathcal A_N)\to C_4$.

### 5.2. The sharp upper bound

Suppose $I<\infty$ and $\limsup T_N\le C_4$. This implies boundedness, so the preceding calculation applies. We obtain

$$
0\le\nu_N([0,1]\setminus\mathcal A_N)=T_N-\nu_N(\mathcal A_N)\longrightarrow0.
\tag{42}
$$

The bound on the complementary integral in Section 4 proves the full interval limit. Pushing forward gives the circle limit, which gives the total limit by testing with one. The total limit implies the assumed upper bound.

To prove the necessary estimate for $M$, observe that $z_N=N^{1/4}|U_N|$. Equations (16) and (28) give

$$
\int_{\mathcal A_N}z_N dx\ll N^{1/4}\frac{H^2}N=H^{-10}.
$$

On the complement use $z_N\le\eta+\eta^{-3}z_N^4$ for each $\eta>0$. By (42) the upper limit of $\int_0^1 z_N dx$ is at most $\eta$. Letting $\eta$ decrease to zero and applying (40) gives $M(N)=o(N^{3/4})$.

### 5.3. A fourth-power bound for dyadic blocks

It remains to show that (11) gives both bounded mass and (42). The following estimate controls all large divisors in (14) at once.

**Lemma 5.** Let $\lambda=2^{1/4}$, $A=2/(1-\lambda^{-1})$ and $f_j=P_{N,2^{j+1}}-P_{N,2^j}$ for $j\ge0$. For every finite set $\mathcal J$ of nonnegative integers,

$$
\int_0^1\left|\sum_{j\in\mathcal J}f_j(x)\right|^4 dx
\le192 A^4N^3\sum_{j\in\mathcal J}\rho_j^4.
\tag{43}
$$

**Proof.** First, for real coefficients $|c_k|\le L$ and integer $K\ge1$, (20) gives

$$
\int_0^1\left(\sum_{k\le K}c_k b(kx)\right)^2 dx
\le\frac{L^2}{12}\sum_{d\le K}
\left(\sum_{u\le K/d}\frac1u\right)^2
\le 3 K L^2.
\tag{44}
$$

The first inequality groups by the gcd and then drops coprimality. For $w\ge1$, $\sum_{u\le w}1/u\le1+\log w\le4w^{1/4}$. Thus the outer sum is at most $16\sqrt K\sum_{d\le K}d^{-1/2}\le32K$.

Write $B=2^j$. The coefficient of $b(kx)$ in $f_j$ is

$$
M(\min(2B,\lfloor N/k\rfloor))-M(\min(B,\lfloor N/k\rfloor)).
$$

It vanishes for $k>N/B$ and has modulus at most $2\rho_j\lambda^{3j}$. From $|b|\le1/2$ and (44), using $B=\lambda^{4j}$, we deduce

$$
\lVert f_j\rVert_\infty\le N\rho_j\lambda^{-j},\qquad
\int_0^1 f_j^2 dx\le12N\rho_j^2\lambda^{2j}.
\tag{45}
$$

For $j\in\mathcal J$ put $P_j=\sum_{k\le j}|f_k|$ and $R_j=\sum_{k\ge j}|f_k|$, with all indices restricted to $\mathcal J$. At each $x$ with $W=\sum_{k\in\mathcal J}|f_k(x)|>0$, take the least $j\in\mathcal J$ with $P_j(x)\ge W/2$. Then $R_j(x)\ge W/2$ as well. Consequently

$$
\left|\sum_{j\in\mathcal J}f_j\right|^4\le16\sum_{j\in\mathcal J}P_j^2 R_j^2.
\tag{46}
$$

Let $w_{jk}=\lambda^{-|j-k|}$ and $h_j=\sum_{k\in\mathcal J}w_{jk}\rho_k^2$. Both row and column sums of $w$ are bounded by $A$. Cauchy's inequality gives $P_j^2\le A\sum_{k\le j}|f_k|^2/w_{jk}$. In (45) the factor $\lambda^{2k}/w_{jk}$ equals $\lambda^{2j}w_{jk}$ for $k\le j$. For $k\ge j$ we have $\lambda^{-k}=\lambda^{-j}w_{jk}$. Hence

$$
\int_0^1P_j^2 dx\le12AN\lambda^{2j}h_j,\qquad
\lVert R_j\rVert_\infty^2\le AN^2\lambda^{-2j}h_j.
$$

The powers of $\lambda$ cancel in the product. Finally $h_j^2\le A\sum_k w_{jk}\rho_k^4$, so $\sum_j h_j^2\le A^2\sum_k\rho_k^4$. Integrating (46) proves (43). $\square$

### 5.4. The finite initial sum

For each fixed $B=2^J$, write $D_N=-1/2-P_{N,B}-\sum_{j\ge J} f_j$ by (14). Only finitely many $f_j$ are nonzero at each order. Lemma 5 bounds the normalized fourth integral of the last sum by $192 A^4\sum_{j\ge J}\rho_j^4$, uniformly in $N$.

The coefficients of $b(kx)$ in $P_{N,B}$ are $M(\min(B,\lfloor N/k\rfloor))$. By (44) its square integral is $O_B(N)$. Summing the absolute values bounds its supremum by $BN/2$. This gives a bounded normalized fourth integral for $1/2+P_{N,B}$. Taking $B=1$ and using (11) proves boundedness of $T_N$ by $|u+v|^4\le8(|u|^4+|v|^4)$.

On the complement of the cells take the reduced approximation of Section 3.1 with $S=H$. We can disregard the rational points in this integral. For irrational $x$ we have $q>H$ and $S_m(1-x)=-S_m(x)$. Reflect if needed. Since $q\le N/H$ and $0<y<H/N$, (17) gives, for $m\le N$,

$$
|S_m(x)|\le\frac{N}{2H}+\frac{2N}{H}+H\le\frac{4N}{H}.
$$

Thus $1/2+P_{N,B}$ has supremum $O_B(N/H)$ there up to a null set. Multiply its squared bound by its square integral and divide by $N^3$. Its complementary contribution is $O_B(H^{-2})$. It follows that

$$
\limsup_{N\to\infty}\nu_N([0,1]\setminus\mathcal A_N)
\le 8\cdot192 A^4\sum_{j\ge J}\rho_j^4 .
$$

Let $J$ tend to infinity. This proves (42) under (11). Sections 5.1 and 4 now yield all the stated conclusions of Theorem 3. The argument leaves open whether the necessary estimate $M(N)=o(N^{3/4})$ by itself suffices for convergence.

## 6. A uniform rate by pairing the two sides

At $T=H$ the tail estimate (27) gives only $O(N^{-1/240})$. We compare $\nu_N$ with $\nu_{2N}$ on a common range of denominators and of $t$. This permits a much wider window than (7). The main error in transferring the height to a rational point comes from its value at the center. After orienting the two sides at an interior point, the center terms cancel up to one jump.

### 6.1. Increments and doubling

Write $R_m(x)=\sum_{k\le m}\lbrace kx\rbrace$. The uncentered form of (14) is

$$
D_n(x)=-\sum_{d\le n}\mu(d) R_{\lfloor n/d\rfloor}(x).
\tag{47}
$$

**Lemma 6.** If $a,q$ are coprime nonnegative integers, $q\ge1$, $y\ge0$ and $x=(a+y)/q$, then

$$
|R_m(x)-R_m(a/q)-q^{-1}R_m(y)|\le\lfloor my\rfloor .
\tag{48}
$$

For $0\le y\le1$ and $a/q,x\in[0,1]$ this gives

$$
|U_n(x)-U_n(a/q)-q^{-1}U_n(y)|\le y(1+\log n).
\tag{49}
$$

Also, for $0\le y\le1$,

$$
|U_{2N}(y/2)-U_N(y)|\le \frac y2(1+\log(2N)).
\tag{50}
$$

**Proof.** Set $J(k,v)=\lfloor(ka+v)/q\rfloor-\lfloor ka/q\rfloor$. On any block of $q$ successive integers $k$, the sum of $J(k,v)$ is $\lfloor v\rfloor$, by permutation of the residues as in (18). For $\ell<k\le\ell+q$, monotonicity therefore puts both

$$
\sum_{\ell<k\le\ell+q} J(k,ky)
\quad\text{and}\quad
\frac1q\sum_{\ell<k\le\ell+q}\lfloor ky\rfloor
$$

between $\lfloor\ell y\rfloor$ and $\lfloor(\ell+q)y\rfloor$. Start with a block of length $s<q$ where $m\equiv s\bmod q$. On this initial block both sums lie in $[0,\lfloor sy\rfloor]$. For the first sum, replace $ky$ by $sy$ and extend to $q$ terms, which adds only nonnegative terms. The bounds for the differences telescope over the initial block and the remaining full blocks. The linear terms in the fractional parts cancel exactly, proving (48). Summing (48) in (47) costs at most $n y\sum_{d\le n}1/d$ before division by $n$.

For doubling, compare the odd fractional part $\lbrace(k-1/2)y\rbrace$ first with $\lbrace ky\rbrace$ and then with $\lbrace(k-1)y\rbrace$. Floor monotonicity puts it between $\lbrace ky\rbrace-y/2$ and $\lbrace(k-1)y\rbrace+y/2$. The even terms give $R_j(y)$ exactly, so

$$
-jy/2\le R_{2j}(y/2)-2R_j(y)\le jy/2-\lbrace jy\rbrace .
$$

A remaining odd term lies in $[0,\lbrace jy\rbrace+y/2]$. It follows for all $m$ that

$$
|R_m(y/2)-2R_{\lfloor m/2\rfloor}(y)|\le my/2.
$$

Put $m=\lfloor2N/d\rfloor$, so $\lfloor m/2\rfloor=\lfloor N/d\rfloor$. Summing in (47) up to $2N$, with $R_0=0$ for the extra terms at order $N$, gives (50) after division by $2N$. $\square$

### 6.2. A bound weighted by distance

The increment error in (49) contains $y$. When we square a height, this error is multiplied by a term involving $U_n(y)$. We estimate $y U_n(y)$ using the periodic function $V(x)=\lbrace x\rbrace(\lbrace x\rbrace-1)$. For $y\ge0$,

$$
2y b(x+y)-y^2\le V(x+y)-V(x)\le 2y b(x)+y^2.
\tag{51}
$$

Indeed, put $k=\lfloor x+y\rfloor-\lfloor x\rfloor$. The differences between successive expressions from left to right are $k(k+1-2\lbrace x\rbrace)$ and $k(k-1+2\lbrace x+y\rbrace)$. They vanish for $k=0$ and are nonnegative for $k\ge1$. Sum (51) for $x=0,y,\ldots,(m-1)y$. Since $b(0)\le b(my)$ and $-1/4\le V\le0$, we get

$$
|y S_m(y)|\le1+my^2.
\tag{52}
$$

Take $N\ge16$, and fix

$$
Q=\tfrac12 N^{1/4},\qquad T=4Q^3=\tfrac12 N^{3/4},\qquad
\delta=L/Q,
\tag{53}
$$

where $L\ge1+\log(2N)$ and $|M(m)|\le L\sqrt m$ for $1\le m\le2N$. Thus $Q\ge1$ and $16Q^4\le n\le32Q^4$ at both orders $n=N,2N$. All estimates through (63) below use only these finite bounds.

Set $B=\lceil Q^2\rceil\le2Q^2$. By (16) with $\alpha=1/2$,

$$
|U_n(x)+P_{n,B}(x)/n|\le2LB^{-1/2}+1/(2n)\le3\delta,\qquad
|U_n(x)|\le4L.
\tag{54}
$$

The second estimate uses the cut at one. At any reduced point $a/q\in[0,1]$ with $q\le8Q$, apply (17) with $y=0$ and use $U_n(0)=0$. The two errors in (54) and the transfer for the short sums give

$$
|U_n(a/q)|\le6\delta+2qB/n\le8\delta.
\tag{55}
$$

For $0\le y\le1/Q$, multiply (54) by $y$ and use (52) term by term. This gives

$$
|y U_n(y)|\le 3L/Q^2+B/n+y^2\sum_{d\le B}1/d\le5L/Q^2.
\tag{56}
$$

### 6.3. Pairing in a common window

At order $n$ take the cells (7) with $q\le Q$, $0<t<T$ and $N$ replaced by $n$. As $2QT=8Q^4<n$, the cells are disjoint and each lies in the interval. Write $\mathcal B_n$ for their union, with the common $Q,T$ understood. Off $\mathcal B_n$ apply the cyclic spacing argument of Section 3.1 with $\lfloor n/T\rfloor$ in place of $\lfloor N/S\rfloor$. This part of the argument needs only $T\le n$. We get $q\le n/T\le8Q$ and $y=|qx-a|<T/n\le1/Q$. Either $q>Q$ or $y=0$. After reflection if needed, (49), (54) and (55) imply

$$
|U_n(x)|\le8\delta+yL+4L/Q+1/n\le14\delta
\qquad(x\notin\mathcal B_n).
\tag{57}
$$

Here the transferred term is zero when $y=0$.

Fix an interior center $c=a/q$ and $0<t<T$. Put $y=t/n$ and write

$$
x_+=c+y/q,\quad x_-=c-y/q,\qquad
u=U_n(x_+),\quad v=-U_n(x_-),\quad s_n=U_n(y)/q .
$$

At zero let both points and both heights equal their right-side values. At one repeat the left-side point and its oriented height. This convention keeps the tests at 0 and 1 separate.

On the right the error in $u-U_n(c)-s_n$ is bounded by $yL$. On the left (15) and (49) at $1-c$ bound $|v-U_n(1-c)-s_n|$ by $yL+1/n$. The two center terms sum to at most $1/n$ in modulus by (15). For the repeated sides the center terms are both zero. Thus, by (55),

$$
\max(|u-s_n|,|v-s_n|)\le10\delta,\qquad
|u+v-2s_n|\le 2yL+3/n.
\tag{58}
$$

![Two oriented heights near one quarter and the residual after averaging them](figures/opposite-sides.png)

*Figure 2. Numerical comparison at $`c=1/4`$, $`n=4096`$, in steps of $`1/400`$ for $`0\le t\le6`$. The upper panel compares $`qu`$ and $`qv`$ with $`F(t)`$. At the center $`qu=-36/4096`$ and $`qv=36/4096`$. The lower panel shows $`qu-F(t)`$, $`qv-F(t)`$ and their average. The opposite center terms drop out of the average. The estimates use the finite reference $`s_n`$.*

By (54) and (56), $|s_n|\le4L$ and $y|s_n|\le5L/Q^2$. Multiplying the second part of (58) by $|s_n|$ therefore costs at most $10L^2/Q^2+12L/n\le22\delta^2$. Write $W_n=u^2+v^2$. Expanding about $s_n$ gives

$$
\begin{aligned}
|W_n-2s_n^2|
&\le (u-s_n)^2+(v-s_n)^2+2|s_n(u+v-2s_n)|\le244\delta^2,\\
(u^2-v^2)^2&\le(20\delta)^2\cdot 2W_n=800\delta^2 W_n.
\end{aligned}
\tag{59}
$$

The second line uses $|u-v|\le20\delta$. Also $y|u|\le5L/Q^2+10\delta/Q=15L/Q^2$ and $|u|\le4L$. Thus $yu^2\le60\delta^2$, and the same holds for $v$.

### 6.4. Comparison and telescoping

Let $g$ be a test in (6). Since the points are within $y$ of $c$, replacing both test values by $g(c)$ costs at most $60\delta^2 W_n$ in the tested fourth powers. Use the identity

$$
2(u^4+v^4)=W_n^2+(u^2-v^2)^2.
$$

It follows from (59) that the paired value $G_n=g(x_+)u^4+g(x_-)v^4$ satisfies

$$
|G_n-g(c)W_n^2/2|\le460\delta^2 W_n.
\tag{60}
$$

For the common coordinate $t$ let $y=t/N$, so the two arguments at zero are $y$ and $y/2$. By (50), $|s_{2N}-s_N|\le yL/2$. By (56), $y|s_N|\le5L/Q^2$ and $y|s_{2N}|\le10L/Q^2$. Hence

$$
|s_{2N}^2-s_N^2|\le10\delta^2,\qquad
|W_{2N}-W_N|\le(244+20+244)\delta^2=508\delta^2.
\tag{61}
$$

Combining (60) and (61) and factoring the difference of the squares gives

$$
|G_{2N}-G_N|\le(460+508/2)\delta^2(W_{2N}+W_N).
\tag{62}
$$

Integrate in $dt/q$, which equals $n|dx|$ at either order. Sum over the oriented cells, pairing each one with the other side at its center, or with itself at an endpoint. This counts every cell twice in both the fourth and the second integrals. After division by two the right side is at most $714\delta^2(E_{2N}+E_N)$. On each complement (57) bounds the absolute tested mass by $196\delta^2 E_n$. This proves the finite estimate

$$
|\nu_{2N}(g)-\nu_N(g)|\le910(L/Q)^2(E_{2N}+E_N).
\tag{63}
$$

Now assume RH. For $0<p<1/2$ put $\eta=(1/2-p)/3$. By (12) one can choose $L\ll_\eta N^\eta$, since $1+\log(2N)\ll_\eta N^\eta$ as well. Equation (22) gives $E_{2N}+E_N\ll_\eta N^\eta$. In (63) the resulting power is $N^{-1/2+3\eta}=N^{-p}$. For any positive integer $k$ it follows that

$$
|\nu_{2^kN}(g)-\nu_N(g)|
\le C_p N^{-p}\sum_{j=0}^{k-1}2^{-jp}
\le\frac{C_p N^{-p}}{1-2^{-p}}.
$$

For each fixed $g$, let $k$ tend to infinity and apply (4). The right side is independent of $g$, proving (6). A test with Lipschitz constant one for the circle distance lifts to a test with Lipschitz constant at most one on the interval. This finishes Theorem 1.

## 7. The shape of a peak in total variation

The indicator of the rationals distinguishes every $\nu_N$ from $\Lambda$. It integrates to zero against $\nu_N$ and to $C_4$ against $\Lambda$. A test that cuts through a peak needs a comparison measure that retains its width.

Take $1\le S$ with $4S^2\le N\le8S^2$. The choice $S=\sqrt N/2$ works for $N\ge4$. In (7) replace both cutoffs $H$ by $S$. The open cells are disjoint by the argument for (28). At a point inside a cell, let $q$ and $t$ denote its denominator and coordinate. Define

$$
V_{N,S}(x)=
\begin{cases}
(F(t)/q)^4&\text{inside a cell},\\
0&\text{elsewhere},
\end{cases}
\qquad \widetilde T_{N,S}=N\int_0^1 V_{N,S}(x)dx.
\tag{64}
$$

**Theorem 7 (Moving profiles).** Assume RH and let $0<p<1/2$. Uniformly for $1\le S$ with $4S^2\le N\le8S^2$,

$$
N\int_0^1 |U_N(x)^4-V_{N,S}(x)|dx
+\left(C_4-\widetilde T_{N,S}\right)\ll_p N^{-p}.
\tag{65}
$$

Both terms on the left are nonnegative. Thus for every real Borel function $g$ on $[0,1]$ with $|g|\le1$,

$$
\left|\nu_N(g)-N\int_0^1 g(x)V_{N,S}(x)dx\right|\ll_p N^{-p}.
\tag{66}
$$

The implied constant is independent of $g$. In addition, for $T\ge1$ and the original cells (7),

$$
|F(T)|\ll_p T^{-p},\qquad
\int_T^\infty F(t)^4dt\ll_p T^{-2p},\qquad
\sup_J\left|q_J^5\nu_N(J)-I\right|\ll_p H^{-2p}.
\tag{67}
$$

In particular (66) applies to the indicator of any Borel set chosen separately for each $N$ and $S$. The first term in (65) is the total variation norm of the difference between $\nu_N$ and the measure with density $NV_{N,S}$.

### 7.1. Increments without a hypothesis on zeros

For $0\le t\le N$ write $b_n=t(1+\log(4n))/n$. At order $n\ge N$ the right side of (50) with $y=t/n$ is $b_n-b_{2n}$. Sum from $n=N$ along the powers of two and use (26) at the final order, keeping $t$ fixed. This proves

$$
|U_N(t/N)-F(t)|\le b_N.
\tag{68}
$$

For the same range $0\le t\le N$, take a reduced $c=a/q$ in $[0,1]$ and either inward sign $\sigma$ as in (7). Then

$$
\left|U_N\left(c+\sigma\frac{t}{qN}\right)-U_N(c)-\sigma\frac{F(t)}q\right|
\le\frac tN(1+\log N)+\frac{b_N}q+\frac{\mathbf 1_{\sigma=-1}}N.
\tag{69}
$$

On the right use (49) directly. On the left apply (49) at $1-c$ and subtract the two reflection corrections in (15). They both lie in $[-1/N,0]$ after normalization. The estimate holds for every $q$, even when the center is absent from the Farey sequence of order $N$.

### 7.2. A bound for finite coefficient sequences

The test in (66) may select only one side of a peak. We therefore need an estimate for the value at its center. At $x=a/q$, subtracting the mean over a period from $b(kx)$ makes the partial sums in $k$ small. Lemma 8 turns this bound on partial sums into a bound for the weighted sum in (14).

**Lemma 8.** Assume RH. Let $N\ge4$, $B\ge1$ and let $a_1,\ldots,a_N$ be real numbers with $|a_k|\le1$ and $|A(m)|\le B$ for every $m\le N$, where $A(m)=\sum_{k\le m}a_k$. For every $\epsilon>0$,

$$
\left|\sum_{k\le N}a_k M(N/k)\right|\ll_\epsilon \sqrt B N^{1/2+\epsilon}.
\tag{70}
$$

**Proof.** Write $P(s)=\sum_{k\le N}a_k k^{-s}$. We first show that for $1/2<\sigma\le1$ and $R\ge1$,

$$
\int_{\mathbb R}|P(\sigma+it)|^2\frac{R dt}{\pi(R^2+t^2)}
\le4B\zeta(2\sigma).
\tag{71}
$$

The kernel calculation is a special case of Weber [9, Lemma 1.1] with the second polynomial equal to one. Integrating $e^{-R|v|}e^{-itv}$ over the two half-lines gives $(R+it)^{-1}+(R-it)^{-1}=2R/(R^2+t^2)$. Fourier inversion gives $e^{-R|v|}$ as the mean of $e^{itv}$ against the density in (71). For $m\le n$, take $v=\log n-\log m$. The integrated term of the square is then

$$
a_n n^{-2\sigma} a_m(m/n)^{R-\sigma}.
$$

With $w_m=(m/n)^{R-\sigma}$ we have $0\le w_1\le\cdots\le w_n=1$. Thus

$$
\left|\sum_{m\le n}a_m w_m\right|
=\left|A(n)-\sum_{m<n}A(m)(w_{m+1}-w_m)\right|\le2B.
$$

Sum over $n$, double the triangle and subtract its nonnegative diagonal to obtain (71). On $[-R,R]$ the density is at least $1/(2\pi R)$. Cauchy's inequality gives $\int_{-R}^R|P(\sigma+it)|dt\ll_\sigma R\sqrt B$. Use $R=1$ and then $R=2^j$ on $2^{j-1}<|t|\le2^j$. Each interval pair costs $O_\sigma(\sqrt B)$ after division by $1+|t|$. Hence for $T\ge2$,

$$
\int_{-T}^T \frac{|P(\sigma+it)|}{1+|t|}dt
\ll_\sigma \sqrt B(1+\log T).
\tag{72}
$$

Fix $\eta=\min(\epsilon/2,1/4)$, $\sigma=1/2+\eta/2$ and $\delta=\eta/4$. We need the following consequence of RH, with the reciprocal extended by zero at the pole,

$$
|1/\zeta(u+it)|\ll_\eta (1+|t|)^\delta
\qquad(\sigma\le u\le2).
\tag{73}
$$

For $|t|\ge4$ let $s_0=2+it$, $r=2-\sigma$ and $R=3/2-\eta/4$. The closed disc of radius $R$ about $s_0$ contains no zero or pole by RH. On it choose the branch $L=\log\zeta$ given near the center by the Euler product. On the disc of radius $1/2$, the series $\sum_{\ell\text{ prime}}\sum_{j\ge1}\ell^{-js}/j$ is bounded absolutely by $\log\zeta(3/2)$. On the larger disc we have $\mathrm{Re} L(s)\le C\log(2+|t|)=H_0$. In fact integrating $\lfloor x\rfloor$ against $s x^{-s-1}dx$ for $\mathrm{Re}(s)>1$ and continuing the fractional part integral gives

$$
\zeta(s)=\frac{s}{s-1}-s\int_1^\infty \lbrace x\rbrace x^{-s-1}dx.
$$

The integral has modulus at most $1/\mathrm{Re}(s)\le2$ on the disc. To bound the coefficients $L(s_0+z)=\sum_{j\ge0}c_jz^j$, use Cauchy's estimate on the smaller disc. On the larger one the $`j`$th positive Fourier coefficient of $H_0-\mathrm{Re} L(s_0+R e^{i\theta})$ is $-c_jR^j/2$. This nonnegative function has mean $H_0-\mathrm{Re} c_0$, so for $j\ge1$,

$$
|c_j|\ll\min\left(2^j,R^{-j}\log(2+|t|)\right).
$$

Choose $0<\lambda<1$ so close to one that $r 2^{1-\lambda}R^{-\lambda}<1$, possible since $r<R$. Bound the minimum by the product of the first factor to the power $1-\lambda$ and the second to the power $\lambda$. The geometric sum for $|z|\le r$ gives $|L(s_0+z)|\ll_\eta(\log(2+|t|))^\lambda$. Since $\lambda<1$, for large $|t|$ this is at most $\delta\log(1+|t|)$. Use $|1/\zeta|=e^{-\mathrm{Re} L}\le e^{|L|}$. This proves (73) for large heights. Continuity of the reciprocal covers the remaining compact rectangle.

Put $y=N+1/2$, $c=1+1/\log y$ and $T=y^3$. For fixed $k$ use the sequence supported on multiples of $k$ with value $\mu(n/k)$ there. Its Dirichlet series is $k^{-s}/\zeta(s)$ for $\mathrm{Re}(s)>1$ and its partial sum through $y$ is $M(N/k)$. The coefficients have modulus at most one. Truncating the integral for each sequence and then summing with coefficients $a_k$ gives

$$
\sum_{k\le N}a_k M(N/k)=
\frac1{2\pi i}\int_{c-iT}^{c+iT}\frac{P(s)}{\zeta(s)}\frac{y^s}{s}ds
+O\left(\frac{Ny\log y}{T}\right).
\tag{74}
$$

To check the truncation, take $v=y/n$, which differs from one. Fourier inversion of $e^{-cu}\mathbf 1_{u>0}$ at $u=\log v$, followed by multiplication by $v^c$, gives the indicator of $v>1$ from the kernel $v^{c+it}/(c+it)$ integrated over the real line with factor $1/(2\pi)$. Integration by parts in $e^{it\log v}$ bounds each discarded tail by a constant times

$$
\frac{v^c}{|\log v|}
\left(\frac1T+\int_T^\infty \frac{dt}{c^2+t^2}\right)
\ll\frac{v^c}{T|\log v|}.
$$

For $y/2\le n\le2y$ we have $v^c\le4$ and $|\log v|\ge|n-y|/(2y)$. Summing the reciprocals of the positive half-integer distances costs $O(\log y)$. For the other $n$, $|\log v|\ge\log2$ and $\sum_n(y/n)^c=y^c\zeta(c)\le ey(1+\log y)$. This proves the claimed error for (74), since we used $N$ sequences. Absolute convergence on the initial line justifies integration term by term on the finite segment.

Move the line to $\sigma$. The integrand is holomorphic throughout the rectangle, including at one. On the horizontal sides $|P|\le N$, $|s|\ge T$ and $|y^s|\le ey$. By (73) their total cost is $O_\eta(NyT^{-1+\delta})$. On the left side $1/|s|\le3/(1+|t|)$, so (72) and (73) give

$$
\left|\int_{\sigma-iT}^{\sigma+iT}\frac{P(s)y^s}{s\zeta(s)}ds\right|
\ll_\eta y^\sigma T^\delta\sqrt B(1+\log T)
\ll_\eta \sqrt B y^{\sigma+6\delta}.
$$

The horizontal and truncation errors are bounded since $T=y^3$ and $\delta\le1/16$. Now $\sigma+6\delta=1/2+2\eta\le1/2+\epsilon$ and $y\le2N$. This proves (70), with a constant independent of the coefficients. $\square$

### 7.3. Two choices of coefficients

For a reduced $c=a/q$ in $[0,1]$ use $a_k=b(kc)+1/(2q)$. These coefficients have modulus at most one. By (17) at $y=0$ and $S_m(0)=-m/2$ we may take $B=2q$. Since $\sum_{k\le N}M(N/k)=1$, the sum in (70) equals $-D_N(c)-1/2+1/(2q)$ by (14). Thus for all $q$,

$$
|U_N(c)|\ll_\epsilon \sqrt q N^{-1/2+\epsilon}.
\tag{75}
$$

For the second choice let $t\ge1$, $N=\lceil4t^2\rceil$ and $a_k=b(kt/N)$. By (52), for every $m\le N$ the partial sum has modulus at most $N/t+t\le2N/t$. Hence $B=2N/t\le16t$ suffices. By (14), (70) and (68),

$$
|F(t)|\ll_\epsilon
\sqrt t N^{-1/2+\epsilon}+\frac1N+\frac{t(1+\log(4N))}{N}.
$$

Taking $\epsilon=(1/2-p)/2$ proves the first bound of (67) since $4t^2\le N\le8t^2$. This gives the forward estimate for the analytic remainder in Section 1.4 from the same lemma that controls the other rational centers.

### 7.4. Comparing the squares everywhere

Now put $\epsilon=(1/2-p)/3$. If $|qx-a|=t/N$ with $0\le t\le S$ and $a/q$ reduced in $[0,1]$, (69) and (75) give

$$
E=\left||U_N(x)|-|F(t)/q|\right|
\ll_\epsilon \sqrt q N^{-1/2+\epsilon}.
$$

Indeed $S/N\le N^{-1/2}$ and $1+\log(4N)\ll_\epsilon N^\epsilon$. By (16) with $B=1$ and (26), $F$ is bounded. For $q\le3\sqrt N$ it follows that

$$
\left|U_N(x)^2-(F(t)/q)^2\right|
\le E^2+2E|F(t)|/q
\ll_\epsilon N^{-1/2+2\epsilon}.
$$

Inside a cell this gives the comparison with $\sqrt{V_{N,S}}$. Outside the cells the approximation in Section 3.1 gives $q\le N/S\le3\sqrt N$ and $|qx-a|<S/N$. Either $t=0$, when $F(0)=0$, or $q>S$, when $(F(t)/q)^2\ll S^{-2}\le8/N$. We have proved, including all the boundary points,

$$
\left|U_N(x)^2-\sqrt{V_{N,S}(x)}\right|\ll_p N^{-1/2+2\epsilon}
\qquad (0\le x\le1).
\tag{76}
$$

### 7.5. Recovering the missing mass

Put $V=V_{N,S}$, $\widetilde T=\widetilde T_{N,S}$ and $I_S=\int_0^S F(t)^4dt$. The change of variables from (32) gives

$$
\widetilde T=2I_S\sum_{q\le S}\frac{\varphi(q)}{q^5},
\qquad C_4-\widetilde T\ge 2\int_S^\infty F(t)^4dt.
\tag{77}
$$

The omitted terms are nonnegative. At $q=1$ alone the missing mass is twice the integral from $S$ to infinity.

Let $A\ll_p N^{-1/2+2\epsilon}$ bound the left side of (76). Where $U_N^4\ge V$, the difference factors as $(U_N^2-\sqrt V)(U_N^2+\sqrt V)\le2A U_N^2$. Where $U_N^4<V$, its positive part is zero. Thus

$$
|U_N^4-V|+(U_N^4-V)\le4A U_N^2.
$$

Integration against $N dx$ gives

$$
N\int_0^1 |U_N^4-V|dx+C_4-\widetilde T
\le4AE_N+|T_N-C_4|.
\tag{78}
$$

The energy is $O_p(N^\epsilon)$ by (22), and the last term is $O_p(N^{-p})$ by (6) with $g=1$. Since $-1/2+3\epsilon=-p$, this proves (65). Bounding $|g|$ by one gives (66).

Finally set $S=T$ and $N=\lceil4T^2\rceil$ for $T\ge1$. Then $4S^2\le N\le8S^2$, so (65) and (77) bound the tail by $O_p(T^{-2p})$ for large $T$. Finiteness of $I$ covers the remaining bounded range. Taking $T=H$ in this estimate and using (32) gives the last bound of (67), since $2p<1$. This proves Theorem 7.

## 8. A spatial test and finite calculations

### 8.1. Removing the largest atom

The atom at zero has relative mass $\zeta(5)/\zeta(4)>(1+2^{-5})90/\pi^4>0.95$ on the circle. Take $g_0(x)=1-\cos(2\pi x)$, which vanishes at both endpoints. By (39) the cosine sum at denominator $q$ is $\mu(q)$. The absolutely convergent product of $\sum_{q\ge1}\mu(q)/q^5$ with $\zeta(5)$ has coefficient $\sum_{q\mid n}\mu(q)$ at $n^{-5}$, so it equals one. Under any of the equivalent assertions of Theorem 3, (36) and (37) give

$$
\frac{\nu_N(g_0)}{T_N}
\longrightarrow
1-\frac{2I/\zeta(5)}{2I\zeta(4)/\zeta(5)}
=1-\frac{90}{\pi^4}=0.0760615970784\ldots .
\tag{79}
$$

This ratio tests the relative weights of the rational points without requiring a numerical value for $I$.

### 8.2. Integrating between successive fractions

Write $A=A_N$, $u_j=j-Ar_j$, $z_j=u_j-1/2$ and $J_k(u)=u^k-(u-1)^k$. At $r_j$ the left and right values are $u_j-1$ and $u_j$. The slope between jumps is $-A$. Since $D_N(0)=0$, summing the changes in the fifth power up to $x$ gives

$$
5A\int_0^x D_N(w)^4 dw=\sum_{0<r_j\le x}J_5(u_j)-D_N(x)^5.
\tag{80}
$$

This also holds at a jump, since the last term uses the right value. Figure 1 uses the ratio of (80) at $x$ and at 1. At 1 the final jump is from $-1$ to zero. Expand $J_5(u_j)=(z_j+1/2)^5-(z_j-1/2)^5$ to obtain

$$
\int_0^1D_N^4 dx=\frac1A\sum_{j=1}^A
\left(z_j^4+\frac{z_j^2}{2}+\frac1{80}\right).
\tag{81}
$$

For the cosine calculation put $Z_k=\int_0^1 e(x)D_N(x)^k dx$. On each gap the derivative of $e(x)D_N(x)^k$ is $e(x)(2\pi i D_N^k-kA D_N^{k-1})$. Summing the changes in $e(x)D_N(x)^k$ with its jumps gives

$$
Z_0=0,\qquad
2\pi i Z_k=kA Z_{k-1}-\sum_{j=1}^A e(r_j)J_k(u_j)
\qquad(1\le k\le4).
\tag{82}
$$

In particular the first step recovers (40). The finite ratio in (79) is $1-\mathrm{Re}(Z_4)/\int_0^1D_N^4 dx$.

For $0<r_j<1/2$ the reflected rank is $A-j$ and its right value is $-u_j$. The pair contributes $10u_j^4+20u_j^2+2$ to the sum in (80) at 1. In (82) we need the real parts of the jump sums for $k=1,3$ and the imaginary parts for $k=2,4$. With $u=u_j$, $c=\cos(2\pi r_j)$ and $s=\sin(2\pi r_j)$, the four contributions in increasing order of $k$ are

$$
2c,\qquad 4us,\qquad (6u^2+2)c,\qquad 8u(u^2+1)s .
$$

Indeed $e(1-r_j)$ is the conjugate of $e(r_j)$, so the real parts add $J_k(u)+J_k(-u)$ times $c$, and the imaginary parts give the difference times $s$. The point 1 and, for $N\ge2$, the point $1/2$ are unpaired. At each of them $u=0$.

The [computation](../computations/verify_moments.py) uses integer ranks and 256-bit ball arithmetic in Arb, described by Johansson [10, §§1 and 2.2]. It checks (81) by direct rational integration for $1\le N\le32$ and encloses $M(N)$ in the first jump sum. Table 1 rounds the [finite enclosures](../computations/intervals.txt) to twelve decimal places.

| $N$ | $A_N$ | $T_N$ | $\nu_N(g_0)/T_N$ |
|---:|---:|---:|---:|
| 256 | 19948 | 0.005616929617 | 0.074753234235 |
| 512 | 79852 | 0.005785907450 | 0.075079855904 |
| 1024 | 318964 | 0.005814569473 | 0.075621037015 |
| 2048 | 1275586 | 0.005844602098 | 0.075806186589 |
| 4096 | 5100020 | 0.005848520577 | 0.075968336393 |
| 8192 | 20401610 | 0.005860471528 | 0.076019814982 |

*Table 1. Normalized fourth moment and spatial test at finite orders. The absolute error in each displayed decimal is less than $`5.1\cdot10^{-13}`$.*

### 8.3. Integrating a finite part of the profile

On $[k,k+1]$ for $k\ge1$, put $a_k=\sum_{m\le k}\varphi(m)/m$, $b_k=\sum_{m\le k}\varphi(m)$ and $c=3/\pi^2$. The new summand at $k+1$ vanishes there. On the whole strip,

$$
F(t)^2=b_k^2 t^{-2}-2a_k b_k t^{-1}+(a_k^2+2b_k c)-2a_k c t+c^2t^2.
$$

Square this Laurent polynomial and call the coefficient of $t^j$ in the result $d_j$. The integral of $F^4$ over the strip is

$$
d_{-1}\log(1+1/k)
+\sum_{\substack{-4\le j\le4\\
j\ne-1}}d_j
\frac{(k+1)^{j+1}-k^{j+1}}{j+1}.
\tag{83}
$$

On $[0,1]$ the integral is $c^4/5$. Summing (83) through $k=9999$ with this initial contribution gives, for $T=10000$,

$$
\begin{aligned}
I_T &\simeq 0.002809503758241044,\\
2 I_T\sum_{q\le9999}\frac{\varphi(q)}{q^5}&\simeq 0.005865001062339236,\\
2 I_T\frac{\zeta(4)}{\zeta(5)}&\simeq 0.005865001062340374 .
\end{aligned}
$$

The displayed values are rounded with absolute error below $10^{-18}$. Nonnegativity gives $C_4>0.00586500106234037$ whenever $I$ is finite. These computations give no numerical upper bound for the integral beyond $T$.

## 9. Formal verification

The [Lean package](../lean/FareyFourthMoment.lean) uses Lean 4.36.0 and the library of the PaperLib contributors [11, Farey and MoebiusAsymptotics]. The [statement checks](../lean/checks/Statements.lean) expand the positive count, the totient normalization, the two target sums and the zeta quotient. Lean represents the interval measures as finite measures on the real line supported on $[0,1]$. The circle map is reduction modulo one. A continuous test on $[0,1]$ extends continuously to the line by holding its endpoint values constant outside the interval.

In Theorem 1, `weak_interval_of_rh` gives the interval limit and `weak_circle_of_rh` gives the limit on the quotient. In `paired_rate_of_rh` the constant and the order threshold precede the choice of test function. For Theorem 2, `Localization.relative_error` bounds every admissible cell at the given order. For Theorem 3 the summable envelope in Lean can be taken equal to the maxima in (11). Conversely any admissible envelope dominates those maxima. The proposition `Upper` expresses the first assertion by requiring $T_N\le C_4+\epsilon$ eventually for every $\epsilon>0$. The proof derives integrability from bounded mass before using the value of the integral.

Lemma 8 is `Prefix.estimate_of_rh`. The formal proof of (70) uses the reciprocal estimate from `LittlewoodRH` and truncated Perron inversion from `MoebiusAsymptotics.Basic`. In Theorem 7, `root_variation_of_rh` proves (65) and `measurable_rate_of_rh` proves (66). The [formula checks](../lean/checks/Statements.lean) also specialize the latter result to arbitrary Borel subsets of the interval. The density `spread` includes the fourth power. Its integral is taken against $N dx$.

In the main proofs under RH the proposition `RiemannHypothesis` is an explicit hypothesis. Separate corollaries in the namespace `Canonical` apply the registered PaperLib declaration of RH. Here is the output of `#print axioms` for the two circle statements.

```text
'FareyFourthMoment.weak_circle_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound]
'FareyFourthMoment.Canonical.weak_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]
```

The extra axiom has type `RiemannHypothesis`. This package supplies no proof of RH.

A clean build and an independent elaboration of all 87 local modules returned identical axiom lists for 249 named theorems. Of these, 213 use the three standard axioms and 36 also use the registered RH axiom. An empty Lean kernel replayed the 66,057 declarations in their combined dependency closure. The [full transcript](../research/Axioms.txt) and [verification record](../research/Audit.md) document the individual dependencies. The kernel checks the analytic results, the jump identity (81) and the limiting ratio (79). The finite numerical enclosures and the figures are separate computations.

To reproduce the proofs, run `lake build` in the Lean package and then `lake env python3 checks/verify.py --jobs 12 --replay`. The second command removes the local build from the search path and elaborates the sources into a fresh directory. It compares all reported axiom lists with the expected lists and checks the dependency closure at trust level zero.

**AI assistance and responsibility.** Peter Hense is the sole human author and takes responsibility for this manuscript. AI coding agents assisted with the mathematical arguments, Lean proofs, numerical checks, figures and drafting. Independent checks used the Lean 4.36.0 kernel and `#print axioms`.

**License.** The author's original work is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

## References

[1] Peter Hense. [The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4](https://doi.org/10.5281/zenodo.25693988). Zenodo preprint, version 1.0.0, 2026.

[2] François Dress. [Discrépance des suites de Farey](https://doi.org/10.5802/jtnb.255). Journal de Théorie des Nombres de Bordeaux 11 (2), 345–367, 1999.

[3] Matthias Kunik. [A scaling property of Farey fractions. Part IV: mean value formulas](https://doi.org/10.1007/s40879-017-0197-6). European Journal of Mathematics 4 (4), 1549–1559, 2018.

[4] Matthias Kunik. [New insight into results of Ostrowski and Lang on sums of remainders using Farey sequences](https://www.math.ovgu.de/math_media/Medien/Institute/IAN/Kunik/Publikationen/kunik_ojac.pdf). Online Journal of Analytic Combinatorics 15, article 11, 1–23, 2020. [DOI](https://doi.org/10.61091/ojac-1511).

[5] Josiah Park. [Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary](https://arxiv.org/abs/2612.25953v1). arXiv:2612.25953v1, 2026-12-16. [aiXiv import](https://aixiv.online/abs/2612.06182).

[6] Jerzy Kaczorowski and Kazimierz Wiertelak. [Oscillations of the remainder term related to the Euler totient function](https://doi.org/10.1016/j.jnt.2010.06.010). Journal of Number Theory 130 (12), 2683–2700, 2010.

[7] John Edensor Littlewood. [Quelques conséquences de l'hypothèse que la fonction $`\zeta(s)`$ de Riemann n'a pas de zéros dans le demi-plan $`\mathrm{Re}(s)>1/2`$.](https://denisevellachemla.eu/transc-CRAS-1912-Littlewood-Redheffer.pdf) Comptes rendus de l'Académie des sciences de Paris 154, 263–266, 1912. Transcription by Denise Vella-Chemla.

[8] Miklós Mikolás. [Farey series and their connection with the prime number problem. I](https://acta.bibl.u-szeged.hu/38568/1/math_013_fasc_002.pdf#page=27). Acta Scientiarum Mathematicarum (Szeged) 13 (2), 93–117, 1949.

[9] Michel J. G. Weber. [Cauchy means of Dirichlet polynomials](https://arxiv.org/abs/1412.7812v1). arXiv:1412.7812v1, 2014-12-25.

[10] Fredrik Johansson. [Arb: Efficient arbitrary-precision midpoint-radius interval arithmetic](https://doi.org/10.1109/TC.2017.2690633). IEEE Transactions on Computers 66 (8), 1281–1292, 2017.

[11] PaperLib contributors. [Formal Papers & PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2). Lean 4 library, revision `5db6070952aefa02768874818dcfe51087ffacb2`, 2026.
