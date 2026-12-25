# Pairwise Coprime Composites with Prescribed Leading and Trailing Binary Digits

Peter Hense · 2026-12-25 · [PDF](prescribed-binary-digits.pdf) · [Lean sources](../lean/)

MSC 2020 11A63, 11N13, 11N25 · binary digits, primes in progressions, short intervals, squarefree products

## Abstract

For every sufficiently large prime $p$ we construct a squarefree composite with $p$ binary digits, all ones in two prescribed end blocks. Every prime factor is one modulo $2p$, and different indices use disjoint sets of primes. With two or three factors the length of each block is proportional to $p$. With $\lfloor\log p\rfloor$ factors it is of order $p/\log p$. We give a Lean proof of the required prime count in short intervals and a simultaneous choice of the factors. A divisibility argument identifies a condition on the factors that no such proper approximation to $2^p-1$ can satisfy.

## A product with two blocks of ones

Consider the two primes $1476001$ and $1467391$. Both are one modulo $3\cdot41$. They are respectively one and minus one modulo 32. Their product satisfies

$$
2^{41}-2^{36}<2165870583391=1476001\cdot1467391<2^{41}-1.
$$

It therefore has 41 binary digits with at least five ones at the beginning and five at the end. Both factors are one modulo 82, as every prime divisor of $2^{41}-1$ must be. Indeed for any odd prime $p$, the order of two at a prime divisor $q$ of $2^p-1$ divides $p$ and exceeds one. Thus $p\mid q-1$, and $q$ is odd.

We ask how much of this information can hold for a sequence of smaller composite integers. We also impose a condition relating different indices. The integers $2^p-1$ and $2^{p'}-1$ are coprime at distinct primes $p,p'$ since a common prime divisor would give two different orders for the same base. Choosing factors independently at every index need not preserve this property.

**Theorem 1.** Consider any one of the three functions

$$
k(p)=2,\qquad k(p)=3,\qquad
k(p)=\max(2,\lfloor\log p\rfloor),
$$

where $\log$ denotes the natural logarithm. There are constants $\alpha>0$ and $P_0$ and a family of finite sets $S(p)$ indexed by primes $p\ge P_0$ with the following properties. Put

$$
B=T=\left\lfloor\frac{\alpha p}{k(p)}\right\rfloor,
\qquad N_p=\prod_{q\in S(p)}q .
$$

Each set consists of $k(p)$ distinct primes $q\equiv1\pmod{2p}$. The sets are pairwise disjoint and the products are pairwise coprime. For every such $p$ we have

$$
B\ge5,\qquad N_p\equiv-1\pmod{2^B},\qquad
2^p-2^{p-T}<N_p<2^p-1.
\tag{1}
$$

With two factors their residues modulo 24 can be taken to be 1 and 7. With three factors all three can be taken to be 7 modulo 24.

The theorem gives three families. Disjointness is asserted within each family. For the fixed choices of $k$ one may write the common block length as $\lfloor\alpha_k p\rfloor$ with $\alpha_k=\alpha/k$. In the third case the length is asymptotic to $\alpha p/\log p$. The example above illustrates (1) at a particular size. It gives no bound for $P_0$.

To read (1) in base two, the smallest $p$-digit integer beginning with $T$ ones is $\sum_{j=p-T}^{p-1}2^j=2^p-2^{p-T}$. The last $B$ digits are the residue modulo $2^B$, here $2^B-1$. The conditions say nothing about the particular pattern of the intervening digits.

Bourgain [1, equations (1.1) and (1.2)] counts primes below $2^n$ with an arbitrary assignment at $r<cn$ positions among $1,\ldots,n-1$, using position zero for the units digit. His asymptotic count is $2^{-r}2^n/\log(2^n)$. Our digit positions form end blocks and the object with prescribed digits is a product. The restrictions on its individual factors and the disjointness between indices enter the construction explicitly.

## The prime count used in the construction

**Theorem 2.** There exist an absolute real $L\ge10$ and an integer $Q_0\ge4$ with the following property. For integers $Q\ge Q_0$ and $a$ coprime to $Q$, and real $\Delta\ge2$ and $X\ge(Q\Delta)^L$, one has

$$
\#\lbrace q\text{ prime}:X-X/\Delta<q\le X, q\equiv a\pmod Q\rbrace\ge\sqrt X.
\tag{2}
$$

The estimate already follows from the work of Thorner and Zaman [2]. We give that deduction first to locate the required range. We then prove (2) by the argument used in the formalization, including the treatment of a possible exceptional zero. The statement supplies no numerical values of $L$ or $Q_0$.

### Deduction from the prime number theorem in progressions

Put $H=X/\Delta$. Since $2\le\Delta\le X^{1/L}$, we have $X^{1-1/L}\le H\le X/2$. Thus $4\le H\le X$ for sufficiently large $Q_0$. With the exceptional real character and zero of [2, Theorem 1.1], set

$$
\lambda=\frac1H\int_{X-H}^X(1-\chi_1(a)t^{\beta_1-1})dt,\qquad
\theta=32/37 .
$$

If there is no exceptional zero use $\lambda=1$ and $\theta=7/12$. For fixed $0<\epsilon<1-32/37$, $H\ge4$ and $\lambda H/\varphi(Q)\ge X^{\theta+\epsilon}$ their estimate reads

$$
\begin{aligned}
\sum_{\substack{X-H<q\le X\\q\text{ prime}, q\equiv a\pmod Q}}\log q
&=\frac{\lambda H}{\varphi(Q)}
\left(1+O_\epsilon\left(\exp(-c_\epsilon\log X/E)\right)\right),\\
E&=\log Q+(\log\Delta)^{2/3}(\log^+\log\Delta)^{1/3}\\
&\quad+(\log X)^{2/5}(\log\log X)^{1/5}.
\end{aligned}
$$

Here $\log^+v=\max(0,\log v)$. In the exceptional case take the exponent $1/2$ in [2, (1.2)] and then apply [2, (1.7)]. For an effectively computable $b_{1/2}>0$ this gives

$$
1-\beta_1\ge b_{1/2}Q^{-1/2},\qquad
\lambda>\frac18\min(1,(1-\beta_1)\log X).
$$

For $\log X\ge1$ put $c=\min(1,b_{1/2})/8$. Then $\lambda\ge cQ^{-1/2}$ in both cases. Since $\varphi(Q)\le Q$ and $\Delta Q^{3/2}\le(Q\Delta)^{3/2}\le X^{3/(2L)}$,

$$
\frac{\lambda H}{\varphi(Q)}
\ge\frac{cX}{\Delta Q^{3/2}}\ge cX^{1-3/(2L)}.
$$

Choose $L$ so that $\nu=1-3/(2L)-32/37-\epsilon>0$. As $X\ge(2Q_0)^L$, increasing $Q_0$ guarantees $cX^\nu\ge1$. Hence $\lambda H/\varphi(Q)\ge X^{\theta+\epsilon}$ even for the larger value of $\theta$, in agreement with [2, (1.8)].

For fixed $L$ the last two terms of $E$ are $o(\log X)$ uniformly since $\log\Delta\le(\log X)/L$. Thus eventually $E\le2(\log X)/L$. We may choose $L$ initially so large that the relative error bounded by a constant times $\exp(-c_\epsilon L/2)$ is at most one half. Dividing by $\log X$ now gives at least $X^{\theta+\epsilon}/(2\log X)$ primes, which exceeds $\sqrt X$ for large $Q_0$ since $\theta\ge7/12$.

## A direct proof with a shifted convolution

The formal proof uses the ray class estimates of [3, 4] over $\mathbb Q$. We give the normalization, since a factor of $\log X$ in the prime weight changes the final comparison. Let

$$
h=\frac1{2\Delta\log X},\qquad b=\frac h4,\qquad
u_b(v)=b^{-1}\mathbf1_{[0,b]}(v),\qquad
w(v)=u_b^{*4}(v-(1-h)).
$$

Here the star denotes additive convolution on the real line. The function $w$ has integral one, is continuous, is bounded by $4/h$ and vanishes off $[1-h,1]$. These facts follow by convolution with a nonnegative function of integral one, starting with the interval density. In particular any integer $n$ contributing at $v=\log n/\log X$ satisfies

$$
X-X/\Delta<X\exp(-1/(2\Delta))\le n\le X.
$$

For $r=b\log X=1/(8\Delta)$, integration of each interval density gives

$$
F(s)=\int_{\mathbb R} w(v)X^{sv}dv
=X^{(1-h)s}\left(\frac{e^{rs}-1}{rs}\right)^4
=X^s\left(\frac{1-e^{-rs}}{rs}\right)^4.
\tag{3}
$$

At zero set $F(0)=1$. On $0\le\mathrm{Re}(s)\le1$ the integral and then (3) give

$$
|F(s)|\le X^{\mathrm{Re}(s)}
\min\left(1,\left(\frac{16\Delta}{|s|}\right)^4\right)\quad(s\ne0).
$$

On the left line the numerator has modulus at most $1+e^{r/2}<3$, and $|-1/2+it|\ge(1+|t|)/4$. Thus $|F(-1/2+it)|\le X^{-1/2}(96\Delta)^4(1+|t|)^{-4}$. Also $X/2\le X e^{-1/(2\Delta)}\le F(1)\le X$.

### Character sums and the exceptional term

For each Dirichlet character $\chi$ modulo $Q$ write $\chi^{*}$ for its primitive inducing character. The characters $\chi$ correspond to ray class characters over $\mathbb Q$ for modulus $Q$ with the real place included. Write $\Lambda(n)=\log q$ for a prime power $n=q^j$, $j\ge1$, and zero otherwise. Form

$$
\mathcal S=\frac1{\log X}\sum_{\chi\bmod Q}\overline{\chi(a)}
\sum_{n\ge1}\Lambda(n)\chi^{*}(n)w(\log n/\log X).
$$

For a prime in the support we have $q>Q$, so $\chi^{*}(q)=\chi(q)$. The character sum is then $\varphi(Q)$ when $q\equiv a\pmod Q$ and zero otherwise. If $P$ denotes the count in (2), the prime terms contribute at most $8Q\Delta(\log X)P$. For $j\ge2$ there are at most $\sqrt X\log X/\log2$ possible pairs $(q,j)$, since $q\le\sqrt X$ and $j\le\log X/\log2$. Bound the character sum in absolute value by $Q$, including at primes dividing $Q$. This gives

$$
\mathrm{Re}(\mathcal S)\le8Q\Delta(\log X)P
+16Q\Delta\sqrt X(\log X)^2.
\tag{4}
$$

Use the explicit formula of [3, `heckeTate_analyticZeros_explicitFormula_and_primeIdeal`] with the weight (3). For each character the inner sum divided by $\log X$ equals

$$
\mathbf1_{\chi\text{ principal}}F(1)
-\sum_{\rho_\chi}F(\rho_\chi)-m_\chi(0)F(0)
+\frac1{2\pi i}\int_{\mathrm{Re}(s)=-1/2}
-\frac{L'}{L}(s,\chi^{*})F(s)ds .
\tag{5}
$$

Here $\rho_\chi$ runs over nontrivial zeros with multiplicity and $m_\chi(0)\le1$ is the order at zero. In fact the Mellin transform of $w(\log y/\log X)$ is $(\log X)F(s)$, accounting for the normalization. Crossing the pole of the principal function gives the positive first term. The logarithmic derivative on the left line is bounded by $C_0\log(Q(3+|t|))$ by [3]. Summing over characters and using (3), the origin and integral cost respectively at most

$$
Q,\qquad O\left(Q(1+\log Q)\Delta^4 X^{-1/2}\right).
\tag{6}
$$

The zero-free region in [3] allows one exceptional simple real zero $\beta_1\in(0,1)$ for a real character $\chi_1$. Put $D=\min(1,(1-\beta_1)\log X)$ in that case and $D=1$ otherwise. The real-zero estimate [4, `stark_rayClass_ratModulus`] gives

$$
1-\beta_1\ge\frac{c_S}{Q^2\log Q},\qquad
D\ge\min(1,c_S)Q^{-2}.
\tag{7}
$$

The second inequality always holds. On the support $v\ge1/2$. For $u\ge0$, $1-e^{-u}\ge\min(1,u)/2$. The least possible main contribution therefore satisfies

$$
F(1)-F(\beta_1)=\int w(v)X^v(1-e^{-(1-\beta_1)v\log X})dv
\ge \frac D4 F(1)\ge\frac{DX}{8}.
$$

If $\chi_1(a)=-1$ the contribution only increases, and in the absence of the exceptional zero we have $F(1)$ alone.

### Summing the other zeros

Write $\rho=\beta+i\gamma$. The remaining inputs of [3] are the following bounds with absolute positive constants $C_0,c_0,C,A$ and $0<\delta_0<1/2$, enlarging $A$ to at least one. Each character has at most $C_0\log(Q(3+|t|))$ zeros with $|\gamma-t|\le1$. Apart from the exceptional pair,

$$
1-\beta\ge\frac{c_0}{\log(Q(3+|\gamma|))}.
\tag{8}
$$

For $U\ge4$ let $N^*(s,U)$ count all nonexceptional zeros in the family with $\beta\ge s$ and $|\gamma|\le U$, with multiplicity. For $1-\delta_0\le s<1$, the log-free density bound with zero repulsion is

$$
N^*(s,U)\le C D_U(QU)^{A(1-s)},\qquad
D_U=\min(1,(1-\beta_1)\log(QU))
\tag{9}
$$

in the exceptional case. Otherwise take $D_U=1$. The factor $D_U$ is needed because the term left after subtraction of a real zero in (5) may be small.

Choose $Q_0\ge16$ and take $L\ge40$ with $L\delta_0\ge30$. Put $Z=Q\Delta$, $U=(32Z)^5$ and $M=QU$. Since $Q\ge Q_0$ and $\Delta\ge2$, we have $Z\ge32$. Thus

$$
32Z\le Z^2,\qquad U\le Z^{10},\qquad
M\le Z^2 Z^{10}=Z^{12}\le X.
$$

Here we used $Q\le Z^2$ and $X\ge Z^L$. In particular $D_U\le D$. We split the sum of absolute values from (5) into three parts.

**High zeros.** For $|\gamma|>U$ the bound in unit intervals and (3) give a total

$$
\ll Q X\Delta^4\sum_{j\ge\lfloor U\rfloor}
\frac{\log(Q(j+4))}{j^4}
\ll Q X\Delta^4(1+\log Q)U^{-2}.
$$

The last step uses $\log(j+4)\ll j$. Dividing by $DX$ and using (7) gives $O(Q^3\Delta^4(1+\log Q)/U^2)=o(1)$ as $Q\to\infty$, uniformly in $\Delta$.

**Zeros to the left.** For $|\gamma|\le U$, $\beta<1-\delta_0$, the same band count bounds the sum by $O(M\log(4M)X^{1-\delta_0})$. The ratio to $DX$ is $O(Z^{14}\log(4Z)Z^{-L\delta_0})=o(1)$.

**Zeros near one.** Set $\eta=c_0/\log(Q(U+3))$. By (8) the remaining zeros have $1-\beta\ge\eta$. In the slice $j\eta\le1-\beta<(j+1)\eta$ for $j\ge1$, use (9) at $s=\max(1-\delta_0,1-(j+1)\eta)$. Its contribution is bounded by

$$
CD M^{A(j+1)\eta}X^{1-j\eta}
\le CDX R^j,\qquad
R=(M^{2A}/X)^\eta .
$$

Since $\log(Q(U+3))\le2\log M\le24\log Z$, we have $R\le\exp(-c_0(L-24A)/24)$ for $L>24A$. Taking $L$ large enough makes $R\le1/(100C+100)$, so $CR/(1-R)\le1/50$. These estimates hold first on finite subsets. The band estimate and the fourth power in (3) ensure absolute convergence when the height restriction is removed.

### Removing the weights

Enlarge $Q_0$ so that each of the first two zero sums is at most $DX/100$. We can use the same allowance for each term in (6) and for higher prime powers in (4). Indeed their ratios to $DX$ are bounded respectively by constant multiples of

$$
Q^3/X,\qquad Q^3(1+\log Q)\Delta^4/X^{3/2},\qquad
Q^3\Delta(\log X)^2/\sqrt X .
$$

Each tends uniformly to zero since $Z\le X^{1/L}$ and $L\ge40$. Subtract the five allowances and the geometric sum from the main contribution. Equations (4) and (5) now give

$$
8Q\Delta(\log X)P\ge
\left(\frac18-\frac5{100}-\frac1{50}\right)DX
=\frac{11}{200}DX.
$$

By (7), $P\gg X/(Q^3\Delta\log X)\ge X^{1-3/L}/\log X$ up to an absolute positive constant. This exceeds $\sqrt X$ for large $Q_0$ and proves Theorem 2. The proof uses a polynomial lower bound for the distance of a real zero from one. It requires no ineffective choice of a Siegel constant.

## From the interval estimate to a family of products

**Lemma 3.** Suppose $k$ is integer-valued with $2\le k(p)\le C_k\log p$ for all sufficiently large integers $p$, for a fixed $C_k>0$. Put $\alpha=1/(4L)$ for the $L$ of Theorem 2. For every sufficiently large prime $p$, set $k=k(p)$ and

$$
B=T=\left\lfloor\frac{\alpha p}{k}\right\rfloor,\quad
Q=3p2^B,\quad X=2^{p/k},\quad \Delta=k2^T .
$$

Then $B\ge5$, $T\le p$, $2^B>8k$, and every reduced residue class modulo $Q$ contains at least $p^2$ primes in $(X-X/\Delta,X]$.

Indeed $p/k\ge p/(C_k\log p)$ grows faster than $\log p$. This proves the assertions on $B$ and $T$ and ensures $Q\ge Q_0$. The key comparison is

$$
L\log(Q\Delta)
=L\log(3pk)+L(B+T)\log2
\le L\log(3pk)+\tfrac12\log X\le\log X.
$$

The last inequality holds eventually since $\log(3pk)=O_{C_k}(\log p)$. Also $(\log X)/2\ge2\log p$ eventually, so $\sqrt X\ge p^2$. Theorem 2 proves the lemma.

### Choosing the residues

Take any of the three schedules in Theorem 1 and the parameters of Lemma 3. In each case we specify distinct odd residues $b_j$ modulo $2^B$ with product minus one. For each of them choose $a_j$ by

$$
a_j\equiv b_j\pmod{2^B},\qquad a_j\equiv1\pmod{3p}.
\tag{10}
$$

The Chinese remainder theorem applies since $p\ge5$ is prime. These are distinct reduced residue classes modulo $Q$. Every prime in the chosen classes is odd and one modulo $p$, hence one modulo $2p$.

**Two factors.** Take $1,-1$. Since $B\ge5$ the residues modulo eight are 1 and 7. Both classes are one modulo three, so the residues modulo 24 are 1 and 7.

**Three factors.** Take $7,23,-161^{-1}$ modulo $2^B$. The inverse exists since $161=7\cdot23$ is odd. As $161\equiv1\pmod{32}$ the residues modulo 32 are $7,23,31$. These are distinct and all seven modulo eight. Together with (10) this gives three residues equal to seven modulo 24.

**A growing number of factors.** Start with $b_j=8j+1$ for $0\le j<k-1$ and put

$$
b_{k-1}\equiv-\left(\prod_{j=0}^{k-2}(8j+1)\right)^{-1}\pmod{2^B}.
$$

The first $k-1$ residues are distinct since $8k<2^B$. Their product is one modulo eight, so the last residue is seven modulo eight and distinct from every preceding one. The choice of the inverse fixes the product modulo the full power of two.

### Keeping the sets disjoint

Choose a common lower threshold within the chosen schedule so that Lemma 3 holds and $k(p)\le p-1$. Visit eligible primes in increasing order. Before processing $p$, fewer than $p$ earlier indices have been visited and each used at most $p-1$ primes. Their union has fewer than $p^2$ elements. Each class in (10) has at least $p^2$ candidates, so choose any unused prime in each. Distinct classes prevent a repetition at this step. Recursion gives a single family, with $S(p)\cap S(p')$ empty for $p\ne p'$. Unique factorization gives coprimality.

For fixed $k=2,3$ the chosen intervals are themselves disjoint at sufficiently large prime indices. Indeed the next odd prime index is at least $p+2$, and the ratio of its upper endpoint to $X$ is at least $2^{2/k}$. Its lower endpoint divided by $X$ is therefore at least $(1-1/64)2^{2/3}>1$. In these two cases Lean states coprimality directly for the products of the chosen primes. Taking $S(p)$ to be the set of those primes gives disjoint sets, since a common prime would divide both products. For variable $k$ the quantity $p/k(p)$ can decrease when $k$ increases, so the exclusion of earlier primes is useful.

### The two strict inequalities

Each chosen prime exceeds $X(1-1/\Delta)$. Bernoulli's inequality yields

$$
N_p>X^k(1-1/\Delta)^k\ge2^p(1-k/\Delta)=2^p-2^{p-T}.
$$

For the other direction, the largest prime is at most $X$ and some other prime is at most $X-1$ since $k\ge2$ and the factors are distinct integers. Consequently

$$
N_p\le(X-1)X^{k-1}=2^p-X^{k-1}<2^p-1 .
$$

Finally (10) gives $N_p\equiv\prod_j b_j\equiv-1\pmod{2^B}$. This proves Theorem 1.

## What the two blocks leave undetermined

**Proposition 4.** Let $p\ge1$, $0\le T\le p$ and $B\ge0$ be integers. Any positive integer $N$ satisfying the congruence and strict inequalities in (1) has $B+T\le p-1$. If also $N>2^{p-1}$, some prime power $q^e\mid N$ satisfies $2^p\not\equiv1\pmod{q^e}$.

Indeed $B>p$ is impossible since the smallest positive representative of minus one would exceed $N$. The positive difference $(2^p-1)-N$ is divisible by $2^B$ and strictly smaller than $2^{p-T}$. Thus $B<p-T$. For the second assertion, if every prime power dividing $N$ divided $2^p-1$, multiplication of the maximal powers at its distinct primes would give $N\mid2^p-1$. The quotient is positive and less than two. This forces equality, contrary to (1).

In Theorem 1 every $N_p$ is squarefree and $T\ge1$. Consequently at least one of its prime factors fails $2^p\equiv1\pmod q$, even though every factor is one modulo $2p$. The congruence $q\equiv1\pmod{2p}$ ensures that the group of units has an element of order $p$. It does not specify the order of two.

## Formal verification

Run `lake build` in `lean`. The entry point `PrescribedBinaryDigits.lean` checks the following declarations. The direct proof of Theorem 2 in `ShortIntervalLinnik` chooses $Q_0\ge1024$, which suffices for the step $Z\ge32$. The comparison with [2] is a separate deduction on paper. The construction in `LinearBitRealization` uses Lemma 3, with separate constants for the two fixed families. The auxiliary file `CompositeRealization` proves the three residue choices for the three-factor case and both divisibility assertions used in Proposition 4. The example is a finite calculation independent of the lower threshold. The axiom output follows with line wrapping adjusted.

Lean 4.36.0 in `PrescribedBinaryDigits.lean`

```text
'MersennePrimes.ShortIntervalLinnik.effective_shortInterval_linnik' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.LinearBitRealization.linear_bit_prime_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.LinearBitRealization.linear_bit_omega2_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.LinearBitRealization.linear_bit_omega3_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.LinearBitRealization.linear_bit_variable_omega_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.CompositeRealization.exact_mersenne_order_top_bit_forces_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.CompositeRealization.composite_bit_budget_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MersennePrimes.example41' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### AI assistance

Peter Hense is the sole author and takes responsibility for the statements, proofs and references. AI coding agents assisted with the research, formalization and drafting. The Lean 4.36.0 kernel independently checked the proofs. The `#print axioms` results above record the logical dependencies of the named declarations.

## References

1. Jean Bourgain. [Prescribing the binary digits of the primes, II](https://arxiv.org/pdf/1307.0398). arXiv 1307.0398v1, Theorem on page 1, 2013.

2. Jesse Thorner and Asif Zaman. [Refinements to the prime number theorem for arithmetic progressions](https://arxiv.org/pdf/2108.10878v2). arXiv 2108.10878v2, Theorem 1.1 and equations (1.2), (1.7), (1.8), 2021.

3. Google DeepMind. [Formal Papers. Global Hecke–Tate continuation, prime ideal theorem, zero-free regions, and explicit formula](https://github.com/google-deepmind/formal-papers/blob/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ClassFieldHecke/HeckeZeroExplicit.lean). PaperLib, NumberTheory, ClassFieldHecke, HeckeZeroExplicit, pinned Lean 4.36.0 source, 2026.

4. Google DeepMind. [Formal Papers. Linnik estimates for ray classes](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory/ClassFieldHecke/Linnik). PaperLib, NumberTheory, ClassFieldHecke, Linnik, SmoothKernel and ContourBounds, 2026.
