# The Mertens Function, Farey Discrepancies, and Li's Criterion Equivalent to the Riemann Hypothesis in Lean 4

**Peter Hense**

2026-12-27 · First version 2026-12-11 · [PDF](mertens-farey-li.pdf) · [Lean 4](../lean/MertensFareyLi.lean)

## Abstract

We prove in Lean 4 that the Riemann hypothesis is equivalent to each of eleven conditions on Möbius sums, ordinary Dirichlet series convergence, Farey discrepancy and Li's coefficients. For the $A$ positive Farey fractions, the integral of the squared counting discrepancy exceeds $A$ times the sum of squared rank deviations by $1/3$. Centering the discrepancy changes the excess to $1/12$. The first Fourier mode recovers the Mertens function and gives the converse for each first-moment bound. We identify Li's coefficients with absolutely convergent real sums over zeros counted with multiplicity. A zero off the critical line forces the coefficients to be unbounded below. We also prove a squarefree counting error of at most $3\sqrt{x}$ for $x\ge1$ and the bound $O_\epsilon(x^{2/5+\epsilon})$ under the Riemann hypothesis. The twelve-way equivalence uses only the standard axioms of Lean.

**MSC 2020** 11M26, 11N37, 11K38, 68V20

**Keywords** Mertens function, Farey fractions, Li coefficients, Riemann hypothesis, Lean 4

## 1. Three ways to detect a zero off the critical line

Write RH for the assertion that every nontrivial zero $\rho$ of the Riemann zeta function has $\mathrm{Re}(\rho)=1/2$. We use the Laurent expansion, Euler product and functional equation in Apostol [1, (25.2.4), (25.2.11) and (25.4.3)–(25.4.4)]. The entire function

$$
X(s)=2\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)
\tag{1}
$$

satisfies $X(1-s)=X(s)$. The residue of $\zeta$ at one is one, so $\Gamma(1/2)=\sqrt{\pi}$ gives $X(1)=X(0)=1$. Its zeros are precisely the nontrivial zeros of $\zeta$. They lie in $0<\mathrm{Re}(s)<1$, are infinite in number and are invariant, with multiplicity, under conjugation and reflection $s\mapsto1-s$ by Apostol [1, §25.10(i)]. Thus a zero off the line gives one on each side.

Let $\mu(n)=(-1)^k$ if $n$ is a product of $k$ distinct primes, including $\mu(1)=1$, and let $\mu(n)=0$ otherwise. Write $M(x)=\sum_{1\le n\le x}\mu(n)$. An estimate $M(x)=O_\epsilon(x^{1/2+\epsilon})$ for every $\epsilon>0$ would make the Dirichlet series of $\mu$ holomorphic to the right of the line. There it would invert $\zeta$ away from its pole, which rules out such a pair of zeros. The reverse implication goes back to Littlewood [2, (3′)–(4)]. Landau [3, p. 202, (1)] records the equivalence in terms of $M$. Our Lean proof uses the result of the PaperLib contributors [4, LittlewoodRH.lean, lines 737–778]. Section 2 gives the analytic argument and the transfer to a reciprocal sum.

The first exponential sum over the positive Farey fractions of order $N$ is exactly $M(N)$. This gives the converses for both first moments in Section 3. In the other direction, the second moment in Franel [5, pp. 198–201] is a quadratic form in the values $M(N/a)$. We derive the constants for the counting function that excludes zero and includes one.

A zero to the left of the critical line has $|1-1/\rho|>1$. In Section 4 we find arbitrarily large exponents at which all the powers of maximal modulus have positive real parts. Their contribution to Li's coefficient has a minus sign and dominates the sum over the other zeros. This proves the bounded-below version of the criterion of Li [6, Theorem 1], a consequence of Bombieri and Lagarias [7, §2, Theorem 1 and Corollary 1].

Bulka [8, Solution.lean, lines 40–56] identifies the Taylor coefficient of index $n$ with a symmetrized sum for $\lambda_{n+1}$. Niedzielski [9, LiCriterion.lean, lines 509–533] proves the nonnegative and strict criteria with multiplicities. The comparison theorem of Niedzielski [9, FCLi.lean, lines 17–19 and 146–165] gives weight two to each distinct zero in the upper half-plane. Here we retain multiplicities and prove that failure of RH gives a coefficient below any prescribed real number. Section 5 describes the single Lean statement combining all eleven tests and the assumptions of its corollaries.

## 2. Möbius sums and ordinary convergence

Take $x\ge1$ real and $N\ge1$ integral. Unqualified sums start at one, and big-O assertions with subscript $\epsilon$ hold for every $\epsilon>0$. Put

$$
R(N)=\sum_{n\le N}\frac{\mu(n)}n,\qquad
L(s)=\sum_{n\ge1}\mu(n)n^{-s},\qquad
\sigma_c=\inf\lbrace u\in\mathbb R:L(u)\text{ converges}\rbrace.
\tag{2}
$$

Convergence means convergence of the partial sums in increasing order of $n$. We take the infimum in the extended real line. For $n>1$ with $k$ distinct prime divisors, summing over subsets gives $\sum_{d\mid n}\mu(d)=(1-1)^k=0$. The sum equals one at $n=1$. Multiplying the two absolutely convergent series for $\mathrm{Re}(s)>1$ therefore gives $L(s)\zeta(s)=1$.

**Proposition 2.1 (Transfer of power bounds).** Let $C\ge0$. If $0<\theta<1$ and $|M(x)|\le Cx^\theta$ for all $x\ge1$, then

$$
|R(N)|\le C\left(1+\frac{2}{1-\theta}\right)N^{\theta-1}
\qquad(N\ge1).
\tag{3}
$$

Conversely, if $0<\theta\le1$ and $|R(N)|\le CN^{\theta-1}$ for every $N\ge1$, then

$$
|M(x)|\le C\left(1+\frac1\theta\right)x^\theta
\qquad(x\ge1).
\tag{4}
$$

**Proof.** Write $P(k)=\sum_{j\le k}a_j$ and $P(0)=0$. Substitution of $a_k=P(k)-P(k-1)$ gives, for integers $0\le A<B$,

$$
\sum_{A<k\le B}a_k w(k)
=P(B)w(B)-P(A)w(A)
+\sum_{k=A}^{B-1}P(k)(w(k)-w(k+1)).
$$

When $A=0$ set $w(0)=0$. For $a_k=\mu(k)$ and $w(k)=k^{-u}$, integrate $u t^{-u-1}$ on each unit interval. The bound on $M$ makes the term at $B$ tend to zero for real $u\ge1$. Thus

$$
\sum_{n>N}\mu(n)n^{-u}
=-M(N)N^{-u}+u\int_N^\infty M(t)t^{-u-1}dt.
\tag{5}
$$

For $1\le u\le2$ the tail has modulus at most $C(1+2/(1-\theta))N^{\theta-1}$. Uniform convergence gives $L(1)=\lim_{u\downarrow1}1/\zeta(u)=0$ because $\zeta$ has a simple pole at one. Hence $R(N)$ is the negative of (5) at $u=1$. In fact the estimate there gives $1+1/(1-\theta)$ in place of the factor in (3).

For the converse take $N=\lfloor x\rfloor$, $a_k=\mu(k)/k$ and $w(k)=k$. Then

$$
M(x)=NR(N)-\sum_{k=1}^{N-1}R(k).
$$

The first term has modulus at most $CN^\theta$. Since $t^{\theta-1}$ is decreasing or constant and integrable at zero, $\sum_{k<N}k^{\theta-1}\le\int_0^N t^{\theta-1}dt=N^\theta/\theta$. This proves (4), including $\theta=1$. $\square$

**Theorem 2.2 (The abscissa and the two partial sums).** Unconditionally $\sigma_c\ge1/2$. Each of the following assertions is equivalent to RH.

1. For each $\epsilon>0$ there is $C_\epsilon>0$ with $|M(x)|\le C_\epsilon x^{1/2+\epsilon}$ for all $x\ge1$.
2. $R(N)=O_\epsilon(N^{-1/2+\epsilon})$.
3. $\sigma_c=1/2$.
4. $L(s)$ converges at every $s$ with $\mathrm{Re}(s)>1/2$.

**Proof.** Suppose first that $L(u)$ converges at a real $u$. Its partial sums $P(t)=\sum_{n\le t}\mu(n)n^{-u}$ are bounded. For $\mathrm{Re}(s)>u$ summation by parts gives

$$
\sum_{n>N}\mu(n)n^{-s}
=-P(N)N^{u-s}+(s-u)\int_N^\infty P(t)t^{u-s-1}dt.
$$

On any nonempty compact subset of that half-plane the right side is $O(N^{-\delta})$ with $\delta=\min(\mathrm{Re}(s)-u)>0$. The finite sums are holomorphic, so their locally uniform limit is holomorphic. For any compact subset of $\mathrm{Re}(s)>\sigma_c$ we may choose such a $u$ to the left of it, by the definition of the infimum. On this half-plane, with $s=1$ removed if necessary, the identity theorem extends $L(s)\zeta(s)=1$ from $\mathrm{Re}(s)>1$. Here $\sigma_c\le1$ by absolute convergence there.

The existence and symmetry of the zeros in Section 1 give a zero with real part at least $1/2$. Consequently $\sigma_c<1/2$ is impossible. Convergence throughout $\mathrm{Re}(s)>1/2$ implies $\sigma_c\le1/2$, and the converse follows from the preceding summation argument. Either assertion excludes zeros to the right of the line and therefore implies RH. No convergence on the line is needed.

Given the bound on $M$ and a complex $s$ with $\mathrm{Re}(s)>1/2$, choose $1/2<\theta<\min(1,\mathrm{Re}(s))$. The same integration as in (5) with $u=s$ bounds the tail by $C_\theta(1+|s|/(\mathrm{Re}(s)-\theta))N^{\theta-\mathrm{Re}(s)}$. Thus the series converges. To pass between the two partial sums use Proposition 2.1 with $\theta=1/2+\min(\epsilon,1/4)$. An asymptotic estimate for $R$ extends to every $N\ge1$ by increasing the constant at finitely many indices. It remains to obtain the bound on $M$ from RH.

Assume RH. Fix $\eta=\min(\epsilon/4,1/8)$ and $\sigma=1/2+\eta$. We first prove the reciprocal estimate of Littlewood [2, (3′)] in the form

$$
|1/\zeta(u+it)|\ll_{\eta,\delta}(1+|t|)^\delta
\qquad(\sigma\le u\le2,\quad\delta>0),
\tag{6}
$$

where the reciprocal has value zero at one. For $|t|\ge4$ use the disk of radius $b=3/2-\eta/2$ about $s_0=2+it$. The closed disk avoids zeros and the pole. Choose a logarithm $H=\log\zeta$ there by the Euler product at the center. For $|z|\le1/2$,

$$
|H(s_0+z)|\le\sum_{p\text{ prime}}\sum_{j\ge1}\frac{p^{-3j/2}}j
=\log\zeta(3/2).
$$

On the larger disk $\mathrm{Re}(H)\le C\log(2+|t|)=U$. Indeed, partial summation of the zeta series and continuation give

$$
\zeta(s)=\frac{s}{s-1}-s\int_1^\infty\lbrace v\rbrace v^{-s-1}dv
\qquad(\mathrm{Re}(s)>0,\quad s\ne1).
\tag{7}
$$

Here $\lbrace v\rbrace=v-\lfloor v\rfloor$ and the integral has modulus at most $1/\mathrm{Re}(s)$. If $H(s_0+z)=\sum_{j\ge0}c_j z^j$, Cauchy's estimate on the smaller disk gives $|c_j|\ll2^j$. On the circle of radius $b$, the $`j`$th Fourier coefficient of $U-\mathrm{Re}(H)$ is $-c_j b^j/2$ for $j\ge1$. Its modulus is at most the mean $U-\mathrm{Re}(c_0)$ by nonnegativity. Thus

$$
|c_j|\ll\min(2^j,b^{-j}\log(2+|t|))\qquad(j\ge1).
$$

Set $r=2-\sigma<b$ and choose $0<\alpha<1$ close enough to one that $r2^{1-\alpha}b^{-\alpha}<1$. Bounding the minimum by the weighted geometric mean with weights $1-\alpha,\alpha$ and summing yields $|H(s_0+z)|\ll_\eta(\log(2+|t|))^\alpha$ for $|z|\le r$. Exponentiation gives (6) at large heights. Continuity covers the remaining compact rectangle.

To recover the sharp cutoff, define $B(y)=\sum_{n\le y}\mu(n)(y-n)$ for real $y\ge1$. For $v>0$ the absolutely convergent integral

$$
\frac1{2\pi i}\int_{2-i\infty}^{2+i\infty}\frac{v^s}{s(s+1)}ds
=\max(1-v^{-1},0)
$$

follows by shifting to $\mathrm{Re}(s)=-k-1/2$ for $v>1$ and to $k+1/2$ for $v<1$, with $k\to\infty$. For fixed $k$ the horizontal integrals tend to zero as the height grows. On either new line, $|s(s+1)|\gg k^2+|\mathrm{Im}(s)|^2$ for $k\ge2$. The vertical integral is therefore $O(v^{-k-1/2}/k)$ for $v>1$ and $O(v^{k+1/2}/k)$ for $0<v<1$. On shifting left the residues at $0,-1$ are $1,-v^{-1}$. Continuity gives the value at one. Apply this formula to $v=y/n$, multiply by $y\mu(n)$ and sum absolutely on the initial line to obtain

$$
B(y)=\frac1{2\pi i}\int_{2-i\infty}^{2+i\infty}
\frac{y^{s+1}}{s(s+1)\zeta(s)}ds.
$$

Shift to $\mathrm{Re}(s)=\sigma$ using (6) with $\delta=\eta$. For fixed $y$ the horizontal sides contribute $O_\eta(y^3 T^{-2+\eta})$ at height $T$, and there is no pole in the strip. Since $B(N+1)-B(N)=M(N)$, subtract the two integrals. On the new line the numerator satisfies

$$
|(N+1)^{s+1}-N^{s+1}|
\ll N^\sigma\min(1+|t|,N).
$$

The bounds come from integrating $(s+1)v^s$ on $[N,N+1]$ and bounding the two powers separately. As $|s(s+1)|\gg(1+|t|)^2$, we get

$$
|M(N)|\ll_\eta N^\sigma
\left(\int_0^N(1+t)^{-1+\eta}dt+
N\int_N^\infty(1+t)^{-2+\eta}dt\right)
\ll_\eta N^{1/2+2\eta}.
\tag{8}
$$

Now $2\eta\le\epsilon$ and $M(x)=M(\lfloor x\rfloor)$, as required. $\square$

### 2.1. Counting squarefree integers

Let $Q(x)$ count positive squarefree integers up to $x$. If $p^2\mid n$ for exactly $k$ distinct primes $p$, then $\sum_{d^2\mid n}\mu(d)=(1-1)^k$ with value one for $k=0$. Thus the sum equals $\mu(n)^2$. Reversing the finite sums yields

$$
Q(x)=\sum_{n\le x}\mu(n)^2
=\sum_{d\le\sqrt x}\mu(d)\left\lfloor\frac{x}{d^2}\right\rfloor.
\tag{9}
$$

The main term comes from $L(2)=1/\zeta(2)=6/\pi^2$. For the last evaluation one can apply Parseval to $v-1/2$ on $[0,1]$. Its constant coefficient is zero, its coefficient at $h\ne0$ is $-1/(2\pi i h)$ by integration by parts and the integral of its square is $1/12$. Hence $1/12=2\zeta(2)/(4\pi^2)$. With $J=\lfloor\sqrt{x}\rfloor$, the floor errors and the omitted tail give, without RH,

$$
\left|Q(x)-\frac{6x}{\pi^2}\right|
\le J+x\sum_{d>J}d^{-2}\le J+\frac{x}{J}\le3\sqrt{x}.
\tag{10}
$$

The last step uses $\sqrt{x}/2\le J\le\sqrt{x}$, also when $1\le x<4$.

**Theorem 2.3 (Squarefree error under RH).** Assume RH. For every $\epsilon>0$ there is $C_\epsilon>0$ such that

$$
\left|Q(x)-\frac{6x}{\pi^2}\right|
\le C_\epsilon x^{2/5+\epsilon}\qquad(x\ge1).
\tag{11}
$$

**Proof.** Montgomery and Vaughan [10, p. 446, Exercise 14(b)] attribute this estimate to Axer. To see the exponent, put $\eta=\min(\epsilon,1/4)$ and choose an integer $1\le Y\le\sqrt{x}$. By Theorem 2.2, $|M(t)|\le C_\eta t^{1/2+\eta}$ for $t\ge1$. Formula (5) at $u=2$ gives

$$
\left|\sum_{d>Y}\frac{\mu(d)}{d^2}\right|
\le C_\eta\left(1+\frac{2}{3/2-\eta}\right)Y^{-3/2+\eta}.
$$

Thus $d\le Y$ in (9) contributes $6x/\pi^2+O_\eta(Y+xY^{-3/2+\eta})$. For $d>Y$, count pairs with $md^2\le x$ by first fixing $m$. Put $K=\lfloor x/(Y+1)^2\rfloor$. The remaining sum is

$$
\sum_{m\le K}\left(M(\sqrt{x/m})-M(Y)\right).
$$

It vanishes if $K=0$. Otherwise $\sqrt{x/m}\ge Y+1$ for every term, so both Mertens values have modulus at most $C_\eta(x/m)^\beta$ with $\beta=1/4+\eta/2<1$. Since $\sum_{m\le K}m^{-\beta}\le K^{1-\beta}/(1-\beta)$ and $K\le x/Y^2$, the contribution is $O_\eta(x^\beta K^{1-\beta})=O_\eta(xY^{-3/2+\eta})$. Balancing $Y$ with $xY^{-3/2}$ suggests $Y=\lfloor x^{2/5}\rfloor$. This choice lies between $x^{2/5}/2$ and $x^{2/5}$, so the error is $O_\eta(x^{2/5+2\eta/5})$. All estimates hold for $x\ge1$ and $2\eta/5\le\epsilon$. $\square$

## 3. Farey ranks and the counting function

List the reduced fractions of denominator at most $N$ in $[0,1]$ as

$$
0=r_0<r_1<\cdots<r_A=1,\qquad A=A_N=\sum_{q\le N}\varphi(q).
$$

Here $\varphi$ is Euler's totient with $\varphi(1)=1$. Each denominator $q$ contributes the reduced numerators $1\le a\le q$. The count excludes $r_0$. With $\delta_i=r_i-i/A$ put

$$
D_N(x)=\mathrm{card}\lbrace 1\le i\le A:r_i\le x\rbrace-Ax
\qquad(0\le x\le1),\qquad
u_i=i-Ar_i=-A\delta_i.
\tag{12}
$$

Write $S_1=\sum_{i=1}^A|\delta_i|$, $S_2=\sum_{i=1}^A\delta_i^2$, $I_1=\int_0^1|D_N(x)|dx$ and $I_2=\int_0^1 D_N(x)^2dx$. We suppress the dependence on $N$ in these four quantities.

We will use $N^2/4\le A\le N^2$. Indeed, the number of ordered coprime pairs in $\lbrace1,\ldots,N\rbrace^2$ is $2A-1$ by reflection in the diagonal, where only $(1,1)$ is coprime. Every other pair has a common prime divisor. The number of such pairs is at most

$$
\sum_{p\text{ prime}}\lfloor N/p\rfloor^2
\le N^2\left(\frac14+\sum_{\substack{m\ge3\\
m\text{ odd}}}m^{-2}\right)
=N^2\left(\frac14+\frac{\pi^2}{8}-1\right)<\frac{N^2}{2}.
$$

Here $\pi^2<10$ follows, for example, from the bounds in the proof of Theorem 4.1. The upper bound follows by counting all pairs.

**Theorem 3.1 (Franel's identity and the two second moments).** For $N\ge1$, write $M_a=M(\lfloor N/a\rfloor)$. Then

$$
\int_0^1D_N(x)dx=-\frac12,\qquad
I_2=AS_2+\frac13,\qquad
\int_0^1(D_N(x)+1/2)^2dx=AS_2+\frac1{12},
\tag{13}
$$

and

$$
12AS_2+1=\sum_{a,b\le N}M_a M_b\frac{\gcd(a,b)^2}{ab}.
\tag{14}
$$

**Proof.** The function starts and ends at zero. At $r_i$ it jumps from $u_i-1$ to $u_i$, including the last jump at one. Reflection permutes the fractions strictly between zero and one, so $\sum_{i=1}^A r_i=(A+1)/2$. It follows that $\sum_i u_i=0$. For any continuous function $g$ on the real line,

$$
A\int_0^1g(D_N(x))dx=\sum_{i=1}^A\int_{u_i-1}^{u_i} g(v)dv.
\tag{15}
$$

In fact $D_N$ has slope $-A$ between successive fractions. Its values on the $`i`$th interval run from $u_{i-1}$ down to $u_i-1$. The upper limits $u_0,\ldots,u_{A-1}$ in the resulting integrals can be shifted by one index after summation because $u_0=u_A=0$.

For $g(v)=v$ the right side is $\sum_i(u_i-1/2)=-A/2$. For $g(v)=v^2$ it is $\sum_i(u_i^2-u_i+1/3)=A^2S_2+A/3$. Replacing $v^2$ by $(v+1/2)^2$ gives $u_i^2+1/12$ on each unit interval. This proves (13). Figure 1 shows how the same jumps give the two constants.

![Order-five Farey discrepancy and the ten intervals of levels crossed by its jumps](figures/farey-jumps.png)

*Figure 1. At order five the ten positive fractions give ten unit jumps. Filled points mark the counted values, open points the left limits. The last jump returns to zero. The right panel shows the intervals in (15). For the uncentered and centered squares their constant terms are $`1/3`$ and $`1/12`$. The drawing uses exact rational endpoints computed in Python. Lean verifies the identities for the mean and the uncentered second moment for every order.*

For (14) we compute the centered integral again. Möbius inversion of the coprimality condition gives, for every $0\le x\le1$,

$$
\sum_{q\le N}\sum_{1\le j\le qx}\sum_{d\mid\gcd(j,q)}\mu(d)
=\sum_{d\le N}\mu(d)\sum_{a\le N/d}\lfloor ax\rfloor
=\sum_{a\le N}M_a\lfloor ax\rfloor.
$$

At $x=1$ the result is $A=\sum_{a\le N}a M_a$. Also $\sum_{a\le N}M_a=\sum_{m\le N}\sum_{d\mid m}\mu(d)=1$. With $b(v)=\lbrace v\rbrace-1/2$ this gives the pointwise expansion

$$
D_N(x)+1/2=-\sum_{a\le N}M_a b(ax).
\tag{16}
$$

The cross integral used by Franel [5, p. 199] and Mikolás [11, p. 105, (24)] is

$$
\int_0^1 b(ax)b(cx)dx=\frac{\gcd(a,c)^2}{12ac}
\qquad(a,c\ge1).
\tag{17}
$$

We follow the subdivision of Landau [3, p. 203, footnote 1]. By periodicity the integral is unchanged when we divide both positive integers $a,c$ by their greatest common divisor. In the coprime case put $x=(j+v)/a$ with $0\le j<a$ and $0\le v<1$. The residues $cj$ permute the classes modulo $a$, whence

$$
\sum_{j=0}^{a-1}b(c(j+v)/a)
=\sum_{j=0}^{a-1}b((j+cv)/a)=b(cv).
$$

For the second equality remove the integer part of $cv$ by a cyclic shift and sum the resulting arithmetic progression. Thus the cross integral equals $a^{-1}\int_0^1 b(v)b(cv)dv$. Subdivide once more into $c$ equal intervals and apply the same identity to obtain $(ac)^{-1}\int_0^1 b(v)^2dv=1/(12ac)$. Restoring the common divisor proves (17).

Squaring (16), integrating the finite sum by (17) and multiplying by twelve yields (14) from (13). This is the formula of Franel [5, pp. 200–201]. Park [12, Lemma 2.1, (2.1)] uses the centered function $D_N+1/2$ and obtains the same quadratic form by Parseval. $\square$

**Theorem 3.2 (The first frequency and a uniform lower bound).** For $N\ge2$,

$$
|M(N)|\le2\pi S_1.
\tag{18}
$$

For every $N\ge1$,

$$
\int_0^1D_N(x)e^{2\pi i x}dx=-\frac{M(N)}{2\pi i},\qquad
|M(N)|\le2\pi I_1,\qquad
\left|D_N\left(\frac1{2N}\right)\right|\ge\frac N8.
\tag{19}
$$

**Proof.** Write $e(t)=\exp(2\pi i t)$. For denominator $q$, inclusion and exclusion over common divisors gives

$$
\sum_{\substack{1\le j\le q\\
\gcd(j,q)=1}} e(j/q)
=\sum_{d\mid q}\mu(d)\sum_{k=1}^{q/d} e(k/(q/d))=\mu(q).
$$

The inner sum vanishes unless $q/d=1$, in which case it is one. Summing over $q\le N$ gives $\sum_{i=1}^A e(r_i)=M(N)$, as in Landau [3, p. 202] and in real form in Mikolás [11, p. 93]. For $N\ge2$ we have $A>1$ and $\sum_i e(i/A)=0$. Subtract these sums and use $|e(v)-e(w)|\le2\pi|v-w|$ to get (18), as in Landau [3, p. 205, (13)]. At $N=1$ the sole shift is zero while $M(1)=1$. At $N=2$ both sides of (18) vanish.

Integrating each counting step against $e(x)$ gives $(1-e(r_i))/(2\pi i)$, including zero contribution at $r_i=1$. Integration by parts gives $\int_0^1 xe(x)dx=1/(2\pi i)$. Subtracting $A$ times this last integral leaves $-M(N)/(2\pi i)$. Taking absolute values proves the middle assertion of (19). Finally, the first positive fraction is $1/N$, so $D_N(x)=-Ax$ on $[0,1/N)$. At $1/(2N)$ its magnitude is $A/(2N)\ge N/8$. The function is continuous there, so even the essential supremum cannot be $o(N)$. $\square$

**Theorem 3.3 (Four Farey criteria).** Each one of the following estimates is equivalent to RH.

$$
\begin{aligned}
S_2&=O_\epsilon(N^{-1+\epsilon}),&
S_1&=O_\epsilon(N^{1/2+\epsilon}),\\
I_2&=O_\epsilon(N^{1+\epsilon}),&
I_1&=O_\epsilon(N^{1/2+\epsilon}).
\end{aligned}
\tag{20}
$$

**Proof.** Suppose RH and fix $\eta>0$. By Theorem 2.2, $|M_a|\ll_\eta(N/a)^{1/2+\eta}$. In (14) write $a=du$, $b=dv$ with $d=\gcd(a,b)$. The kernel becomes $1/(uv)$. Taking absolute values and dropping coprimality gives

$$
12AS_2+1
\ll_\eta N^{1+2\eta}
\sum_{d\le N}d^{-1-2\eta}
\left(\sum_{u\le N/d}u^{-3/2-\eta}\right)^2
\le C_\eta N^{1+2\eta}.
\tag{21}
$$

Both sums are bounded independently of $N$. Division by $A\ge N^2/4$ gives the discrete second moment, and (13) gives the continuous second moment. Take $\eta=\epsilon/2$. Cauchy–Schwarz gives $S_1^2\le AS_2$ and $I_1^2\le I_2$. With $A\le N^2$ these yield the two first moments.

Conversely, each second-moment bound implies the corresponding first-moment bound by the same inequalities. Either first-moment bound implies $|M(N)|\ll_\epsilon N^{1/2+\epsilon}$ by (18) or (19). We absorb the single value $M(1)$ and pass to real $x$ by taking the floor. Theorem 2.2 gives RH. $\square$

## 4. Li's coefficients and the zeros of the completed function

Every zero in this section is counted with its analytic multiplicity. For a nontrivial zero $\rho$ put $w=w(\rho)=1-1/\rho$. Direct calculation gives

$$
w(1-\rho)=w^{-1},\qquad w(\overline\rho)=\overline w,\qquad
|w|^2=1+\frac{1-2\mathrm{Re}(\rho)}{|\rho|^2}.
\tag{22}
$$

For integers $n\ge0$ define

$$
a_n(\rho)=\mathrm{Re}(1-w(\rho)^n),\qquad
\lambda_n=\sum_\rho a_n(\rho).
\tag{23}
$$

The real part in (23) is taken before summation. To justify this order we first record the zero estimate

$$
\sum_\rho |\rho|^{-2}<\infty.
\tag{24}
$$

Indeed (7) gives $|(s-1)\zeta(s)|\ll(1+|s|)^2$ for $\mathrm{Re}(s)\ge1/2$. For $|s|\le T$ there, the integral defining $\Gamma(s/2)$ has modulus at most $4+\Gamma(1+T/2)$ by splitting at one and bounding the two powers of the integration variable separately. Stirling's formula and (1) now give $\log\max_{|s|\le T}|X(s)|\ll T\log(2T)$ for $T\ge2$, using reflection into $|1-s|\le T+1$ for the other half. Since $X(0)=1$, Jensen's formula on the disk of radius $2T$ gives

$$
(\log 2)\sum_{|\rho|\le T}1
\le\log\max_{|s|\le2T}|X(s)|\ll T\log(2T).
$$

One can take a limit of radii if a zero lies on the boundary. The dyadic annulus $2^j<|\rho|\le2^{j+1}$ contributes $O((j+1)2^{-j})$ to (24) for $j\ge1$. There are finitely many remaining zeros and none is zero.

For $n\ge2$, expanding the difference of two geometric sums gives

$$
1-w^n=n(1-w)-(1-w)^2\sum_{j=0}^{n-2}(n-1-j)w^j.
\tag{25}
$$

Since $0<\mathrm{Re}(1/\rho)=\mathrm{Re}(\rho)/|\rho|^2<|\rho|^{-2}$, we obtain the bound

$$
|a_n(\rho)|\le
\frac{n+\tfrac12 n(n-1)\max(1,|w|)^{n-2}}{|\rho|^2}.
\tag{26}
$$

For $n=1$ the first term suffices, and $a_0=0$. Since $w(\rho)\to1$ as $|\rho|\to\infty$, (24) and (26) give absolute convergence in (23) for each fixed $n$, as in Bombieri and Lagarias [7, §2, Lemma 1]. Given a tolerance, choose a finite set outside which the sum of absolute values is smaller than the tolerance. Either cutoff $|\mathrm{Im}(\rho)|\le T$ or $|\rho|\le T$ contains that set for large $T$. Both cutoffs are finite because the real parts are bounded. Any finite enlargement satisfies the same error bound. Conjugation cancels the imaginary parts on either symmetric cutoff, so the corresponding complex partial sums also tend to $\lambda_n$.

**Theorem 4.1 (The generating function).** Near $z=0$, with $s=(1-z)^{-1}$,

$$
G(z)=s^2\frac{X'(s)}{X(s)}
=\sum_{n\ge0}\lambda_{n+1}z^n,\qquad
\lambda_{n+1}=\frac{G^{(n)}(0)}{n!}.
\tag{27}
$$

In particular $\lambda_0=0$ by definition and, with $\gamma$ Euler's constant,

$$
\lambda_1=1+\frac{\gamma}{2}-\frac12\log(4\pi),\qquad
\frac{45}{2000}<\lambda_1<\frac{47}{2000}.
\tag{28}
$$

**Proof.** The product in Apostol [1, (25.2.12)] has prefactor $(2\pi)^s e^{-s-\gamma s/2}/(2(s-1)\Gamma(1+s/2))$ for $\zeta(s)$. Multiplying by the factor in (1) and using $\Gamma(1+s/2)=(s/2)\Gamma(s/2)$ yields

$$
X(s)=e^{Bs}\prod_\rho(1-s/\rho)e^{s/\rho},\qquad
B=\frac12\log(4\pi)-1-\frac{\gamma}{2}.
\tag{29}
$$

On compact sets away from the zeros, the tail logarithms are $O(|\rho|^{-2})$ uniformly, since the linear terms cancel. The logarithmic derivatives obey the same bound, as $1/(s-\rho)+1/\rho=s/(\rho(s-\rho))$. Termwise differentiation therefore gives

$$
H(s)=\frac{X'(s)}{X(s)}=B+\sum_\rho\left(\frac1{s-\rho}+\frac1\rho\right).
$$

Subtract the expansion at $1-s$ from the one at $s$. The constant and the convergence terms cancel, while $H(1-s)=-H(s)$. Thus

$$
H(s)=\frac12\sum_\rho
\left(\frac1{s-\rho}+\frac1{s-(1-\rho)}\right).
\tag{30}
$$

The PaperLib contributors [4, HadamardZeta.lean, lines 1407–1458] prove (30) with the two fractions under one summation sign. Splitting them into separate series would lose the cancellation of the terms of order $1/|\rho|$.

Choose $R_0\ge2$ bounding every $|w(\rho)|$ and hence every $|w(\rho)^{-1}|$ by (22). If $|z|<1/(2R_0)$ then $s=(1-z)^{-1}$ cannot be a zero, since $s=\rho$ would give $z=w(\rho)$ of modulus at least $1/R_0$. With $w'=w(1-\rho)$ we have

$$
\frac{s^2}{s-\rho}=\frac1{1-z}-\frac{w'}{1-w'z}.
$$

Indeed $w'=-\rho/(1-\rho)$ and the right side is $1/((1-z)(1-\rho+\rho z))$. Interchanging $\rho$ and $1-\rho$ gives the other term. Their half-sum has coefficient

$$
P_n(\rho)=\frac12(2-w^{n+1}-(w')^{n+1})
\tag{31}
$$

at $z^n$. To sum these coefficient identities over the zeros, use $1-w=1/\rho$ and $1-w'=1/(1-\rho)$ in the finite geometric sums. They give

$$
2\rho(1-\rho)P_n(\rho)
=\sum_{k=0}^n\left((1-\rho)w^k+\rho w^{-k}\right)
=\sum_{k=0}^n\sum_{j=-k}^k w^j.
\tag{32}
$$

For the second equality substitute $\rho=1/(1-w)$, so the inner expression is $(w^{k+1}-w^{-k})/(w-1)$. Its modulus is bounded by $1+2\sum_{j=1}^k R_0^j\le4R_0^k$. Summing over $k$ costs at most $8R_0^n$. Since $|\rho|/|1-\rho|=|w|^{-1}\le R_0$, this proves

$$
|P_n(\rho)|\le4R_0^{n+1}|\rho|^{-2}.
\tag{33}
$$

Equations (24) and (33) allow us to interchange the two sums for $|z|<1/(2R_0)$. The sum of $P_n$ is real by conjugation. Its real part is $\lambda_{n+1}$ because reflection permutes the zeros in (23). Multiplying (30) by $s^2$ now gives (27) and Taylor's formula gives the derivative identity.

Integrating (27) and choosing the logarithm with value zero at $z=0$ gives the expansion of Keiper [13, p. 767, (20)]

$$
\log X((1-z)^{-1})=\sum_{m\ge1}\frac{\lambda_m}{m}z^m.
$$

This accounts for both the factor $m$ and the index shift. Lagarias [14, pp. 1690–1691, (1.4)–(1.5)] writes the expansion at one with negative subscripts. Reflection in (22) makes the two signs agree here. To recover the derivative in Li [6, Theorem 1], take the residue of $G(z)z^{-m}dz$ at zero. Since $ds=s^2dz$ and $z=(s-1)/s$, it is the residue of $H(s)s^m(s-1)^{-m}ds$ at one. Integration by parts around a small circle and $(s^m/(s-1)^m)'=-ms^{m-1}/(s-1)^{m+1}$ give

$$
\lambda_m=\frac{1}{(m-1)!}
\left.\frac{d^m}{ds^m}\left(s^{m-1}\log X(s)\right)\right|_{s=1}
\qquad(m\ge1).
\tag{34}
$$

Replacing $X$ by $\xi$ adds a polynomial of degree at most $m-1$ before differentiation, so the coefficient is unchanged.

At $s=0$ every summand of $H(0)-B$ vanishes. Hence $\lambda_1=G(0)=H(1)=-B$, proving the formula in (28). The constant called `Complex.ramanujanTau` in PaperLib is $2+\gamma-\log(4\pi)=2\lambda_1$.

To verify the interval in (28), write $h_m=\sum_{k\le m}1/k$. For $f(t)=1/t$ the trapezoid error on $[k,k+1]$ is

$$
\frac{f(k)+f(k+1)}2-\int_k^{k+1}f(t)dt
=\frac12\int_k^{k+1}(t-k)(k+1-t)f''(t)dt.
$$

Two integrations by parts give this identity. The integral on the right lies between zero and $1/(6k^3)$ since $f''(t)=2/t^3$. Summing from $m$ to infinity and comparing the decreasing tail with an integral yields

$$
0<\gamma-\left(h_m-\log m-\frac{1}{2m}\right)
\le\frac{1}{6m^3}+\frac{1}{12m^2}.
\tag{35}
$$

For the bounds on $\pi$, let $T(b)=\sum_{j=0}^5(-1)^j b^{-2j-1}/(2j+1)$. For $b>1$ the alternating series bounds $\arctan(1/b)$ between $T(b)$ and $T(b)+1/(13b^{13})$. Twice applying the tangent doubling formula gives $\tan(4\arctan(1/5))=120/119$. The difference $4\arctan(1/5)-\arctan(1/239)$ is positive and less than $4/5<\pi/2$. Its tangent is $(120/119-1/239)/(1+120/(119\cdot239))=1$, so the difference equals $\pi/4$. The two rational bounds at $5,239$ give $3.14159<\pi<3.14160$.

For $x\ge1$ put $v=(x-1)/(x+1)$. Integrating the geometric series for $2/(1-v^2)$ gives

$$
0\le \log x-2\sum_{j=0}^8\frac{v^{2j+1}}{2j+1}
\le\frac{2v^{19}}{19(1-v^2)}.
\tag{36}
$$

Apply (36) to $2$ and to the two endpoints for $\pi/2$. Substitution in (35) with $m=32$, $\log m=5\log2$, and in $\log(4\pi)=3\log2+\log(\pi/2)$ gives

$$
0.5771<\gamma<0.5773,\qquad 2.5310<\log(4\pi)<2.5311.
$$

Thus $0.0230<\lambda_1<0.02315$, which implies (28). $\square$

**Theorem 4.2 (Li's criterion).** Each of the following assertions is equivalent to RH.

1. $\lambda_n\ge0$ for every $n\ge1$.
2. $\lambda_n>0$ for every $n\ge1$.
3. The sequence $(\lambda_n)_{n\ge0}$ is bounded below.

If RH fails, for every real $B_0$ there is $n\ge1$ with $\lambda_n<B_0$.

**Proof.** Under RH, (22) gives $|w|=1$, so $a_n(\rho)\ge0$. Fix $n\ge1$. There is a zero $\rho=1/2+it$ with $t>2n+1$ because the zeros are infinite, bounded subsets contain finitely many of them and conjugation preserves them. For this zero

$$
w=\frac{t^2-1/4+it}{t^2+1/4},\qquad
0<n\arg w=n\arctan\frac{t}{t^2-1/4}
<\frac{2n}{t}<1.
$$

It contributes $1-\cos(n\arg w)>0$. Thus every coefficient of positive index is strictly positive.

If RH fails, reflection supplies a zero with real part below $1/2$. By (22) at least one modulus $|w|$ exceeds one. Pick $b$ strictly between one and this modulus. Only finitely many indices have $|w|\ge b$ because $w\to1$ at infinity. Hence $W=\max_\rho |w(\rho)|>1$ is attained on a nonempty finite collection $E$ of indices. Taking the maximum of $b$ and the remaining moduli in that finite list gives $1<r<W$ with $|w|\le r$ off $E$. Use $r=b$ if the remaining list is empty. Equations (24) and (26) give, for $n\ge2$,

$$
\left|\sum_{\rho\notin E}a_n(\rho)\right|
\le\left(n+\frac{n(n-1)}2 r^{n-2}\right)
\sum_\rho|\rho|^{-2}\ll n^2r^n.
\tag{37}
$$

For each index in $E$ set $v_\rho=w(\rho)/W$. Partition $[-1,1]^2$ into $8$ by $8$ boxes of side $1/4$, assigning boundary points to one box. For every integer $k\ge0$, record the boxes of the real and imaginary coordinates of all $v_\rho^k$ as one tuple. A fixed tuple occurs infinitely often. Hold its first occurrence $k_0$ fixed and take later occurrences $k$. The differences $n=k-k_0$ are arbitrarily large, and for all indices in $E$ simultaneously

$$
|v_\rho^n-1|=|v_\rho^k-v_\rho^{k_0}|\le\frac{\sqrt2}{4},
\qquad
\mathrm{Re}(v_\rho^n)=1-\frac12|v_\rho^n-1|^2\ge\frac12.
$$

With $e$ the number of indices in $E$, (37) now gives along these differences

$$
\lambda_n\le e-\frac{e}{2}W^n+C n^2r^n\longrightarrow-\infty,
\tag{38}
$$

because $n^2(r/W)^n\to0$. This is the simultaneous approximation step in Bombieri and Lagarias [7, §2, proof of Theorem 1], written for positive powers by (22). It rules out every fixed lower bound. Conversely strict positivity implies nonnegativity and hence lower boundedness since $\lambda_0=0$. $\square$

## 5. The combined equivalence in Lean

In [Core](../lean/MertensFareyLi/Core.lean), `riemannHypothesis_tfae` uses `List.TFAE` to express the equivalence of twelve propositions. The list starts with Mathlib's `RiemannHypothesis`, then takes the four conditions of Theorem 2.2, the four estimates of Theorem 3.3 in the order $S_2,S_1,I_2,I_1$, and the three conditions of Theorem 4.2. Each theorem gives the two directions of its tests, so RH connects every pair. The squarefree estimate (11) is a separate consequence of RH.

The [statement checks](../lean/checks/Statements.lean) import the core and expand the mathematical conventions of the list. They use ordinary partial sums with zero term omitted, a count of positive fractions with a weak upper cutoff, and the sum of the real parts over the divisor of $X$ with multiplicities. The variable $N$ in (20) is integral, while $x$ in (10) and (11) is real.

The formal proofs and the calculations above sometimes take different routes. The Lean proof of Theorem 2.2 uses the library version of Littlewood's theorem. For (13) Lean integrates the first two powers on successive intervals. In (27) it proves a local power series and its derivative formula. The residue calculation (34) translates this formula to Li's original convention. The rational estimates (35)–(36) provide an independent check of the weaker interval in (28) certified by Lean.

We built the package with Lean 4.36.0 and warnings treated as errors. We re-elaborated its six modules in an empty output directory and ran `#print axioms` on all 96 public declarations. Table 1 groups the results. The three standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The root module re-exports `Core` and `Unconditional`.

| Module | Definitions | Theorems and lemmas | Axioms |
| --- | ---: | ---: | --- |
| `MertensBounds` | 1 | 17 | Standard |
| `FareyFranelLandau` | 5 | 23 | Standard |
| `LiCriterion` | 5 | 30 | Standard |
| `Core` | 0 | 1 | Standard |
| `Unconditional` | 0 | 14 | Standard plus RH |
| `MertensFareyLi` | 0 | 0 | Re-exports |
| Total | 11 | 85 | 96 declarations |

*Table 1. Public declarations by module. The check files are separate from the library.*

The [complete output](../research/Axioms.txt) gives one axiom list for each group. The following two entries show the combined theorem and one corollary.

```text
'MathPapers.MertensFareyLi.riemannHypothesis_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.MertensFareyLi.Unconditional.mertens_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.RiemannZeta.re_eq_half_of_eq_zero.megatheoremAx✝]
```

The name `Unconditional` means that these corollaries have no explicit RH argument. They instantiate the RH declaration of the PaperLib contributors [4, RiemannHypothesis.lean, line 183]. Its private axiom has type `RiemannHypothesis`. All fourteen corollaries require that axiom. An external proof of RH is outside this build.

The [dependency check](../lean/checks/Replay.lean) traces every type and proof. It also checks that the RH module is absent from the transitive imports of the 82 standard declarations. It replayed the union of 70,285 required declarations in an empty Lean kernel at trust level zero, then compared their types with the originals. No additional axioms occurred. The [audit record](../research/Audit.md) gives the pinned sources, commands and scope of these checks.

**AI assistance.** Peter Hense is the sole human author and takes responsibility for the mathematics, formalization and exposition. AI coding agents assisted with the proofs, verification scripts and manuscript. The Lean 4.36.0 kernel independently checked the formal proofs. The `#print axioms` results above distinguish the assumptions of the core and of the fourteen corollaries.

## References

[1] Tom M. Apostol. [Zeta and related functions](https://dlmf.nist.gov/25). NIST Digital Library of Mathematical Functions, Chapter 25, release 1.2.9, 2026-12-15.

[2] John Edensor Littlewood. [Quelques conséquences de l'hypothèse que la fonction $`\zeta(s)`$ de Riemann n'a pas de zéros dans le demi-plan $`\mathrm{Re}(s)>1/2`$.](https://denisevellachemla.eu/transc-CRAS-1912-Littlewood-Redheffer.pdf) Comptes rendus de l'Académie des sciences de Paris 154 (1912), 263–266.

[3] Edmund Landau. [Bemerkungen zu der vorstehenden Abhandlung von Herrn Franel](https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1924/PPN252457811_1924.pdf#page=209). Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1924), 202–206.

[4] PaperLib contributors. [Formal Papers & PaperLib](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2). Lean 4 library, revision `5db6070952aefa02768874818dcfe51087ffacb2`, 2026.

[5] Jérôme Franel. [Les suites de Farey et le problème des nombres premiers](https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1924/PPN252457811_1924.pdf#page=205). Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1924), 198–201.

[6] Xian-Jin Li. [The positivity of a sequence of numbers and the Riemann hypothesis](https://doi.org/10.1006/jnth.1997.2137). Journal of Number Theory 65 (1997), no. 2, 325–333.

[7] Enrico Bombieri and Jeffrey C. Lagarias. [Complements to Li's criterion for the Riemann hypothesis](https://doi.org/10.1006/jnth.1999.2392). Journal of Number Theory 77 (1999), no. 2, 274–287. [Authors' copy](https://websites.umich.edu/~lagarias/doc/bombieri.pdf).

[8] Nicholas Bulka. [Li's criterion for the Riemann Hypothesis](https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/tree/35df682f3b709ffe5fbcfdd452dfa964bd622b87). Lean 4 formalization, [PALOMAR-2026-09-05-000005, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-09-05-000005-v1.json), 2026.

[9] Skyler Niedzielski. [Analytic equivalences to the Riemann hypothesis: Distinct-zero Li, $`L^2`$ Beurling–Nyman, and Weil positivity criteria](https://github.com/ChironTheCentaur/rh-lab-rh-criteria/tree/dda5889819e2f7a7d9fb6a23f5410ec20b547f2e). Lean 4 formalization, [PALOMAR-2026-12-10-000037, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-10-000037-v1.json), 2026.

[10] Hugh L. Montgomery and Robert C. Vaughan. [Multiplicative Number Theory I. Classical Theory](https://doi.org/10.1017/CBO9780511618314). Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, 2006. [Conditional estimates](https://doi.org/10.1017/CBO9780511618314.015), 419–451.

[11] Miklós Mikolás. [Farey series and their connection with the prime number problem. I](https://acta.bibl.u-szeged.hu/38568/1/math_013_fasc_002.pdf#page=27). Acta Scientiarum Mathematicarum (Szeged) 13 (1949), no. 2, 93–117.

[12] Josiah Park. [Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary](https://arxiv.org/abs/2612.25953v1). arXiv:2612.25953v1, 2026-12-16. [aiXiv:2612.06182v1](https://aixiv.online/abs/2612.06182).

[13] J. B. Keiper. [Power series expansions of Riemann's $`\xi`$ function](https://doi.org/10.1090/S0025-5718-1992-1122072-5). Mathematics of Computation 58 (1992), no. 198, 765–773.

[14] Jeffrey C. Lagarias. [Li coefficients for automorphic $`L`$-functions](https://doi.org/10.5802/aif.2311). Annales de l'Institut Fourier 57 (2007), no. 5, 1689–1740.
