# Euler's 65 Idoneal Numbers under Dirichlet GRH

Peter Hense · 2026-12-12

## Abstract

We prove the sharp upper bound $1848$ for Euler's idoneal numbers without enumerating discriminants.
We assume that the quadratic Dirichlet $L$-functions in Theorem 3 are nonnegative at $1/2$, as Dirichlet GRH implies.
In the theta integral for an imaginary quadratic field we retain ideals of norm $dj^2$, where $d$ is a squarefree product of ramified primes.
Convexity reduces the estimate to ten inequalities in the logarithms of small integers.
The sharp bounds are $1365$ for odd idoneal numbers and $462$ for those congruent to $2$ modulo $4$.
A reflection argument gives an elementary reduction to fundamental discriminants. Lean 4 verifies the reduction and the contradiction from a theta comparison that we prove in the text.
A separate Lean proof establishes the completeness of Euler's list of 65 numbers under Dirichlet GRH by combining a finite verification with a weighted split-prime bound for $n\ge34^4$.

## Euler's list

Write $E$ for Euler's list.

$$
\begin{gathered}
1,2,3,4,5,6,7,8,9,10,12,13,15,16,18,21,22,24,25,28,30,33,\\
37,40,42,45,48,57,58,60,70,72,78,85,88,93,102,105,112,120,\\
130,133,165,168,177,190,210,232,240,253,273,280,312,330,345,\\
357,385,408,462,520,760,840,1320,1365,1848.
\end{gathered}
$$

For $n>0$ put $\mathcal O_n=\mathbb Z[\sqrt{-n}]$.
Its discriminant is $-4n$ even when $\mathcal O_n$ is a proper suborder of the ring of integers.
We write $\mathrm{Pic}(\mathcal O_n)$ for the group of invertible fractional ideals modulo principal ideals.

**Theorem 1.** Assume Dirichlet GRH. For every positive integer $n$ the following conditions are equivalent.

1. $n$ belongs to $E$.
2. Every $x\in\mathrm{Pic}(\mathcal O_n)$ satisfies $x^2=1$.
3. No positive integers $a<b<c$ satisfy $n=ab+bc+ca$.

A hypothetical idoneal number above 1848 gives two incompatible bounds on a theta sum.
The central value bounds it above by zero. Convexity in the logarithms of the ramified primes makes it strictly positive. Section 3 gives both inequalities.

For $n\ge34^4$, the complete Lean proof uses Theorem 4 to produce an odd prime $p<\sqrt n$ for which $-n$ is a nonzero square modulo $p$.
Such a prime yields a triple and an ideal class whose square is nontrivial.

Weinberger's result concerns imaginary quadratic fields [1].
Kani deduces the classification of idoneal numbers, including those for which $-4n$ is nonfundamental [2].
For example, the entry $n=16$ corresponds to $\mathbb Z[4i]$, of discriminant $-64$, inside $\mathbb Z[i]$.

Enamakel proved the equivalence of conditions 1 and 3 under GRH in Lean [3].
His split-prime theorem applies from $10^8$ onwards.
We lower the cutoff by estimating the contribution of proper prime powers in the character sum.

## Primitive reduced forms

Write a positive definite integral binary quadratic form as $[A,B,C]$, with discriminant $B^2-4AC$.
We use proper equivalence under $\mathrm{SL}_2(\mathbb Z)$.
A reduced form satisfies $|B|\le A\le C$, with $B\ge0$ if $|B|=A$ or $A=C$.
For discriminant $-4n$, the middle coefficient is even.
A primitive reduced form represents a class of square one precisely when

$$
B=0 \quad\text{or}\quad A=B \quad\text{or}\quad A=C.
$$

PaperLib proves this criterion using Tau Ceti's reduced forms [4, 5].

**Proposition 2.** For $n>0$ the group $\mathrm{Pic}(\mathcal O_n)$ contains an element $x$ with $x^2\ne1$ if and only if there are integers $A,b,C$ satisfying

$$
0<2b<A<C,\quad AC=n+b^2,\quad \gcd(A,2b,C)=1.
\tag{1}
$$

*Proof.* If a reduced representative fails all three equalities, the sign convention excludes $B=-A$ as well.
Setting $2b=|B|$ gives (1).
Conversely, $[A,2b,C]$ is primitive and reduced and fails all three equalities.

We define `Idoneal` by positivity and the absence of a witness (1).
The equivalence with the Picard condition is `idoneal_iff_pic`.
For the ternary condition put $u=A-b$ and $v=C-b$.
Equation (1) gives

$$
0<b<u<v,\quad n=bu+uv+bv.
$$

In the reverse direction, a triple gives $A=b+u$ and $C=b+v$, but the coefficients can have a common factor.
For instance, $(b,u,v)=(2,4,6)$ gives $n=44$ and the form $[6,4,8]$.
We check the absence of triples directly for the members of $E$.

## The upper bound from the central value

**Theorem 3.** Assume $L(1/2,\chi_{-4m})\ge0$ for every squarefree $m>462$ congruent to $1$ or $2$ modulo $4$.
Then every idoneal number $n$ satisfies $n\le1848$.
If $n$ is odd then $n\le1365$, and if $n\equiv2\pmod{4}$ then $n\le462$.

Dirichlet GRH implies the sign hypothesis. Here $\chi_D$ denotes the Kronecker character of discriminant $D$. For $D=-4m$ it is real and nonprincipal.
Its $L$-function is positive on the real axis to the right of $1$ by the Euler product and has no zero on $(1/2,\infty)$ under GRH. Continuity gives the weak inequality at the endpoint.

Suppose an idoneal $n$ violates one of the three bounds.
If $4\mid n$ then $n>1848$ and we put $m=n/4$. Otherwise put $m=n$.
By Kani's Corollary 14 [2], $m$ is squarefree and idoneal.
Section 7 proves this reduction directly by reflection.
We have either $m\equiv1\pmod{4}$ with $m>1365$ or $m\equiv2\pmod{4}$ with $m>462$.
In particular $D=-4m$ is fundamental.

Write $K=\mathbb Q(\sqrt{-m})$, $h=h(K)$ and $R=\prod_{p\mid D}p$.
Since every class has square one, Gauss's genus formula gives $2h=2^{\omega(R)}$, the number of divisors of $R$ [2].

### The contribution of ramified ideals

For $u>0$ we sum over nonzero integral ideals of $K$ with Gaussian weight,

$$
 A(u)=\sum_{\mathfrak a}\exp(-\pi u^2 N\mathfrak a/\sqrt m).
$$

We group the ideals by class [6].
Choose an integral representative $I$ of each class.
The ideals in its inverse class are $(\alpha)I^{-1}$ for $0\ne\alpha\in I$, with exactly two generators $\pm\alpha$ for each principal ideal since $m>462$.
The lattice $I\subset\mathbb C$ has covolume $\sqrt{m}N(I)$, since $I$ has index $N(I)$ in $\mathbb Z[\sqrt{-m}]$.
Dividing by the square root of that covolume gives a lattice $L_I$ of covolume one, with squared lengths $N((\alpha)I^{-1})/\sqrt m$.
Thus $2A(u)+h$ is the sum of the theta series of the $L_I$, including their origins.
The dual of a planar lattice of covolume one is its rotation by a right angle, as one sees from an oriented basis and its dual.
Poisson summation therefore gives

$$
 A(u)=u^{-2}A(1/u)+\frac{h}{2}(u^{-2}-1).
$$

Termwise integration for $\mathrm{Re}(s)>1$ and the Euler product for $\zeta_K$ give

$$
 2\int_0^\infty A(u)u^{2s-1}du
 =(\sqrt m/\pi)^s\Gamma(s)\zeta(s)L(s,\chi_D)=Z(s).
$$

Splitting the integral at one and substituting the formula for $A(u)$ on $(0,1)$ gives

$$
 Z(s)=2\int_1^\infty A(u)(u^{2s-1}+u^{1-2s})du
       +\frac{h}{2}\left(\frac1{s-1}-\frac1s\right).
$$

The integral converges locally uniformly by Gaussian decay.
Since $\zeta(1/2)<0$ by the alternating series for the eta function,

$$
 4\int_1^\infty A(u)du-2h
 =Z(1/2)=m^{1/4}\zeta(1/2)L(1/2,\chi_D)\le0.
$$

For every $d\mid R$, take the product of the ramified prime ideals over $p\mid d$.
Multiplication by $(j)$ for $j=1,2,\ldots$ gives ideals of norms $dj^2$.
All these norms are distinct by uniqueness of the squarefree part.
Put $z_d=\frac14\log m-\frac12\log d$ and
$\theta(v)=\sum_{j\in\mathbb Z}\exp(-\pi j^2v)$.
Retain only these ideals and integrate each family up to $\max(1,e^{z_d})$.
Indeed $dj^2/\sqrt m=j^2 e^{-2z_d}$, and the sum over $j\ge1$ is half the theta series with its constant term removed.
All omitted terms are nonnegative. Subtracting one per divisor accounts for $2h$ and gives

$$
 \sum_{d\mid R} T(z_d)\le Z(1/2)\le0,\quad
 T(z)=2\int_1^{\max(1,e^z)}\left(\theta(u^2e^{-2z})-1\right)du-1.
$$

### A convex lower bound

For $z\ge0$, Jacobi's identity gives $\theta(u^2e^{-2z})=(e^z/u)\theta(e^{2z}/u^2)\ge e^z/u$.
Integration yields $T(z)\ge1+2e^z(z-1)$.
The derivative of the last expression is $2ze^z$.
Replacing $e^z$ in the derivative by its Taylor polynomial of degree four and integrating from zero gives $T(z)\ge P(z)$, where

$$
 P(z)=-1+v^2+\frac23v^3+\frac14v^4+\frac{1}{15}v^5+\frac{1}{72}v^6,
 \quad v=\max(z,0).
$$

For $z\le0$ both functions equal $-1$. Each positive power of $v$ here is convex and nondecreasing, hence so is $P$.

Let $p_1<\cdots<p_k$ be the odd prime divisors of $m$, and put $a(p)=\frac14\log p$.
The divisors of $R$ correspond to signs $\epsilon_p=\pm1$, with the negative sign for $p\mid d$.
Set $x=(a(2),a(p_1),\ldots,a(p_k))$ and $t=\frac14\log(m/R)$.
Thus $t=0$ for even $m$ and $t=-a(2)$ for odd $m$.
Since $z_d=t+\sum_{p\mid R}\epsilon_p a(p)$, we obtain

$$
 U(t,x)=\sum_{\epsilon\in\lbrace-1,1\rbrace^{k+1}}
 P\left(t+\sum_{i=0}^k\epsilon_i x_i\right)\le0.
$$

For fixed $t$ this sum is convex in the vector $x$, symmetric in its coordinates and even in each coordinate.
It therefore increases weakly with each nonnegative coordinate.
Averaging a group of coordinates cannot increase the sum, by convexity applied to their permutations. The sum is also nondecreasing in $t$.
Appending a zero coordinate doubles the sum. Appending any other coordinate gives at least twice the original sum.

### Bounds by the number of odd prime factors

The table gives lower bounds for $U$ at the indicated coordinates.
Each row includes $a(2)$ in addition to the coordinates $a(b)$ for the displayed tuple $b$.
For the rational evaluation replace $a(b)$ by $\ell(b)/4000$, including $b=2$.
Use $t=0$ in the even rows and round $t$ down to $-694/4000$ in the odd rows.

$$
\begin{array}{c|rrrrrrrrr}
 b&2&3&5&7&11&13&14&17&23\\
\hline
 \ell(b)&693&1098&1609&1945&2397&2564&2639&2833&3135
\end{array}
$$

$$
\begin{array}{c|l|rc|l|r}
 m & b & U> & m & b & U> \\
\hline
 \text{even}&(14,14)&1.315 & \text{odd}&(11,11,11)&3.087\\
 &(3,5,23)&1.502 &&(3,5,7,17)&0.124\\
 &(3,7,17)&1.076 &&(3,5,11,13)&2.517\\
 &(3,11,13)&2.431 &&(3,5,7,11,13)&40.029\\
 &(5,7,11)&0.078 \\
 &(3,5,7,11)&5.818
\end{array}
$$

To verify the logarithms, write $b=2^j(1+y)/(1-y)$ with $0\le y<1/3$ and use
$\log b\ge j\log 2+2\sum_{r=0}^3 y^{2r+1}/(2r+1)$.
The same series at $y=1/3$ through $r=6$, with the tail bounded by a geometric series, gives $0.693147<\log 2<0.694$.
For the second table start with $P$ and replace the current function $f(u)$ by $f(u+x_i)+f(u-x_i)$ for each rounded coordinate.
Evaluation at the rounded $t$ uses only rational arithmetic.
For example, the row $(5,7,11)$ uses the four numerators $693,1609,1945,2397$ and gives $U>78/1000$.

Suppose first that $m$ is even and $m>462$.
If $k\le2$, pad the odd coordinates with zeros to length two.
Their mean is $\log(m/2)/8>a(14)$ since $m/2>231>14^2$.
If $k\ge4$, the first four odd primes are at least $3,5,7,11$ respectively.

For $k=3$ write $m=2pqr$ with $p<q<r$.
If $p\ge5$, use $(5,7,11)$. If $p=3$ and $q\ge11$, use $(3,11,13)$.
For $m=30r$, the size bound gives $r>15$.
The classes $r\equiv3,5\pmod{7}$ give $7\mid m+1$ and $7\mid m+4$, respectively.
Both yield a witness (1) for $m$ with $A=7$ and $b=1$ or $2$, contradicting idoneality.
The primes 17 and 19 lie in these classes, so $r\ge23$.
For $m=42r$ we have $r>11$, and $r\equiv3\pmod{5}$ gives $5\mid m+4$, a witness with $A=5$ and $b=2$.
Since $13\equiv3\pmod{5}$, we get $r\ge17$.

Now suppose $m$ is odd and $m>1365$.
For $k\le3$, pad to length three and average. The mean is $\log(m)/12>a(11)$ since $1365>11^3$.
For $k\ge5$, use $(3,5,7,11,13)$.
For $k=4$, either $p_3\ge11$, giving $(3,5,11,13)$, or the first three primes are $3,5,7$.
In the latter case $p_4>1365/105=13$, so $p_4\ge17$.

In either case we have proved

$$
 0<U(t,x)\le\sum_{d\mid R}T(z_d)\le Z(1/2)\le0.
$$

The contradiction proves Theorem 3. The entries $1365$, $462$ and $1848$ attain the three bounds.

## Finite verification

### The two searches through 1848

The inequalities $b<A/2$ and $A<C$ give

$$
3A^2 < 4AC-4b^2=4n.
$$

It suffices to enumerate $A\le\lfloor\sqrt{4n/3}\rfloor$ and $1\le b<A/2$.
For each pair the only possible $C$ is $(n+b^2)/A$.
The test takes the integer quotient and checks the product, the strict inequality $A<C$ and the gcd.

The integers $1\le n\le1848$ for which the search finds no witness form exactly the list $E$.
The kernel also verifies that $E$ has length 65 and no repetitions.
For every entry the second search omits the gcd test and uses $A<50$, since $4\cdot1848<3\cdot50^2$.
It finds no triple. Every omitted integer in this range has a primitive witness and hence a triple.

Together with Theorem 3, this proves Theorem 1. The full Lean proof uses the sieve below and Theorem 4 in place of Theorem 3.

### A residue sieve for $1849\le n<34^4$

Fix a modulus $A$ and an integer $b$ with $0<2b<A$ and $\gcd(A,2b)=1$.
Every integer in the progression

$$
n\equiv-b^2\pmod{A},\quad n\ge A^2
$$

has a witness.
Indeed $C=(n+b^2)/A$ is integral and strictly greater than $A$, and the first two coefficients already have gcd one.
For example, $1849\equiv-1\pmod{5}$ gives the form $[5,2,370]$.

We take the 21 odd primes from 3 through 79 as moduli.
For each $A$ we put a bit at every admissible residue $-b^2\bmod A$ in a mask of length $A$.
If $T$ holds $2^k$ periods, its bitwise union with a copy shifted left by $A2^k$ holds twice as many.
After $21-\lfloor\log_2 A\rfloor$ doublings the mask has at least $2^{21}$ positions.

To start at $s=1849$, prepend $A^2-s$ zero bits when $s<A^2$.
Otherwise discard the first $(s-A^2)\bmod A$ bits.
Each set bit at position $i$ now supplies a witness for $n=s+i$.
The kernel verifies that the union of the masks has all $34^4-1849=1334487$ required bits set.
This proves `classification_below`.

## A lower bound for the weight of split primes

Let $\Lambda$ denote the von Mangoldt function. For a positive integer $x$ put

$$
w_x(m)=\Lambda(m)(1-m/x),\quad S(x)=\sum_{1\le m<x} w_x(m).
$$

For $n>0$ define

$$
W_n(x)=\sum_{\substack{p<x, p\text{ prime}\\p\nmid 2n, (-n/p)=1}}w_x(p),
$$

where $(-n/p)$ is the Legendre symbol.
Any prime counted by $W_n(x)$ with $x\le\sqrt n$ gives a witness in (1).

**Theorem 4.** Assume Dirichlet GRH. For integers $t\ge34$ and $1\le n<(t+1)^4$,

$$
W_n(t^2)\ge t^2/256.
$$

### Pairing the prime powers

Fix a prime $p$ and $j\ge1$ with $a=p^j<t$. Put $y=a/t$.
The powers $p^{2j}$ and $p^{2j+1}$ are $a^2$ and $pa^2$.
Their combined weight below $t^2$, divided by $\log p$, is

$$
1-y^2+\max(0,1-py^2)\le \frac83(1-y).
$$

If $py^2\ge1$, use $1+y\le2$.
Otherwise the left side is at most $2-3y^2$, and the difference between $\frac83(1-y)$ and this upper bound is $((9y-4)^2+2)/27$.
Every proper prime power below $t^2$ occurs in exactly one pair.
Summing gives the estimate `prime_power_bound`

$$
\sum_{\substack{1\le m<t^2\\m\text{ composite}}} w_{t^2}(m)
\le \frac83 S(t).
$$

### The character sum

Let $\chi$ be the primitive character inducing the Kronecker character of discriminant $-4n$.
Its conductor $q$ divides $4n$. Write

$$
B_\chi(x)=\sum_{1\le m<x} w_x(m)\chi(m).
$$

We use the following two formalized estimates under GRH for integers $x\ge1$ [3, 7].

$$
\begin{aligned}
|S(x)-x/2|&\le\sqrt{x}/20+3,\\
|B_\chi(x)|&\le(\sqrt{x}+2+3/x)\frac23(\log q+5/3)+\log x+1.6
\quad(\chi\ne1).
\end{aligned}
$$

Both estimates assume that Dirichlet $L$-functions have no zeros for $\mathrm{Re}(s)>1/2$, with $s=1$ excluded for the principal character.
PaperLib derives this from Dirichlet GRH [4].
For $\chi=1$, the inequality $\mathrm{Re}(B_\chi(x))\ge0$ suffices.

Consider $S(x)+\mathrm{Re}(B_\chi(x))$.
At a prime $p\nmid 2n$ we have $\chi(p)=(-n/p)$.
The contribution is therefore zero for a nonsquare and $2w_x(p)$ for a square.
The primes dividing $2n$ contribute at most $2\log(2n)$, since their product divides $2n$.
For the remaining prime powers we use $1+\mathrm{Re}(\chi(m))\le2$ and the pairing estimate.
Thus

$$
S(t^2)+\mathrm{Re}(B_\chi(t^2))
\le 2W_n(t^2)+2\log(2n)+\frac{16}{3}S(t).
$$

### The explicit constant

Combining the bounds and using $q\le4n$ gives

$$
\begin{aligned}
2W_n(t^2)\ge{}&
\frac{t^2}{2}-\frac{t}{20}-3
-\left(t+2+\frac{3}{t^2}\right)\frac23\left(\log(4n)+\frac53\right)\\
&-\log(t^2)-1.6-2\log(2n)
-\frac{16}{3}\left(\frac t2+\frac{\sqrt t}{20}+3\right).
\end{aligned}
$$

For $y>0$, the tangent bound $\log(y/32)\le y/32-1$ gives $\log y\le y/32+2.47$.
Since $n<(t+1)^4$, we obtain

$$
\log(4n)\le t/8+11.4,\quad
\log(2n)\le t/8+11,\quad
\log(t^2)\le t/16+4.94.
$$

For $t\ge34$ we also have $3/t^2\le0.01$ and $\sqrt t\le t/5$.
After these substitutions and subtraction of $t^2/128$, the right side is bounded below by

$$
\frac{157}{384}(t-34)^2+\frac{22811}{1440}(t-34)+\frac{32699}{36000}>0.
$$

This proves Theorem 4.

*Proof of Theorem 1 by split primes.* For $n\ge34^4$ let $t=\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor$.
Then $t^4\le n<(t+1)^4$.
Since $W_n(t^2)>0$ by Theorem 4, there is an odd prime $p<t^2$ with $p\nmid n$ and $(-n/p)=1$.
Choose a root $b$ of $-n$ modulo $p$ with $0<2b<p$.
As $p$ is prime, $\gcd(p,2b)=1$.
Put $C=(n+b^2)/p$. Since $n>p^2$, we have $C>p$.
The primitive form $[p,2b,C]$ satisfies (1).
The integers $b,p-b,C-b$ are positive, strictly increasing and have sum of pairwise products $n$.
This excludes every $n\ge34^4$. Section 4 covers all smaller $n$.

The rounded choice of $t$ cannot give $W_n(t^2)>0$ for every $n>1848$.
For $n=2335$ we get $t=6$, and `rounding_example` proves $W_{2335}(36)=0$.
The next prime, $37$, yields $2335+12^2=37\cdot67$ and hence the triple $(12,25,55)$.

## Lean verification

The package pins Lean 4.36.0 and a common Mathlib revision for all dependencies [8].
The definitions of the ternary condition and the known list come from `Weinberger.Statement`, which reproduces the statement in Formal Conjectures [3, 9].
We prove that the set obtained from $E$ equals the imported finite set.
Applying `completeness_of_grh` to a proof of GRH gives a term of type `Idoneal.IdonealCompletenessStatement`.

Run the following commands in `07-euler-idoneal-numbers/lean`.

```sh
lake build
lake env lean checks/Audit.lean
bash checks/replay.sh
```

The audit covers 61 public theorems, both character sum estimates and the GRH declaration.
The script replays each module in a separate process.
The length and distinctness checks use no axioms.
The other 51 theorems outside `Unconditional` and both imported estimates use only the three standard axioms.

The theorem `Central.positive_of_counterexample` in `EulerIdonealNumbers.Theta` proves that a violation of any of the three bounds forces $\sum_{d\mid R}T(z_d)>0$ for a fundamental discriminant $-4m$.
This deduction requires no hypothesis on zeros.
`Central.sharp_bounds` takes the central sign and one additional argument, `Central.Comparison`.
The latter is the inequality $\sum_{d\mid R}T(z_d)\le Z(1/2)$ proved in Section 3.1. Its formalization remains open.
`Central.exclusion` obtains the sign from Dirichlet GRH and retains that comparison as an explicit hypothesis.
The audit also checks the ten rational lower bounds.
The command `lake env lean checks/AnalyticImports.lean` checks that neither analytic argument imports the sieve or the GRH axiom.

Theorem 4 is `splitWeight_lower` in `EulerIdonealNumbers.Riesz`.
For Theorem 1 we combine it with `classification_below`, checked by `decide +kernel`.
The separate theorem `classification` verifies the list below $10^8$ without GRH.
Neither proof imports the `native_decide` certificates in `Weinberger.Compute` [3].

The eight theorems in `Unconditional` apply PaperLib's Dirichlet GRH declaration.
They rely on the additional axiom shown below.
This package does not compile a proof of GRH.

```text
'MathPapers.EulerIdonealNumbers.completeness_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathPapers.EulerIdonealNumbers.Unconditional.completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.megatheoremAx✝]
```

## An elementary proof of the reduction

The proof of `Idoneal.reduce` recovers the part of Kani's Corollary 14 needed in Section 3.
We use the fact that a form whose class has square one is properly equivalent to its reflection [4, 5].

### A divisibility bound

Suppose $n$ is idoneal and $[A,2b,C]$ is primitive with $A>0$ and $AC=n+b^2$.
Composing a proper equivalence to its reflection with $(X,Y)\mapsto(X,-Y)$ gives an integral automorphism $M$ of determinant $-1$.
Write $(x,y)$ for its first column and $H$ for the symmetric matrix of the form.
The first diagonal entry of $M^tHM=H$ and the lower left entry of $HM=M^{-t}H$ give

$$
 A^2=(Ax+by)^2+ny^2,\quad A\mid 2bx+Cy.
$$

If $A\nmid 2b$, then $y\ne0$, since otherwise $x=\pm1$.
For any $d\mid\gcd(A,2b)$ we have $\gcd(d,C)=1$, so $d\mid y$.
Hence

$$
 A\nmid 2b\quad\Longrightarrow\quad nd^2\le A^2.
$$

If $4m$ is idoneal, then $m$ is idoneal.
Indeed, a witness $[A,2b,C]$ for $m$ has $3A^2<4m$.
For odd $A$ use $[A,4b,4C]$ at $4m$. It is primitive and $A\nmid4b$ since $0<2b<A$.
The bound with $d=1$ gives $4m\le A^2$.
For even $A$ we have odd $C$ and use $[4A,4b,C]$ with $d=4$, again giving $4m\le A^2$.
Both conclusions are impossible.

### Odd square divisors

Let $n=p^2s>462$ be idoneal, with $p$ an odd prime.
Whenever $0<2u<p$ and $p\nmid s+u^2$, the form $[p^2,2pu,s+u^2]$ is primitive.
Taking $d=p$ gives $s\le1$.
If $s=1$, then $p>5$ and we may use $u=2$.
Since $p\mid y$, put $y=pv$. The norm equation reduces to $(x+2v)^2+v^2=1$ with $v\ne0$.
Thus $v=\pm1$ and $x=-2v$. The divisibility $p^2\mid4px+5pv$ would force $p\mid3$.

For $s>1$ and $p\ge5$, one of $u=1,2$ works because $s+1$ and $s+4$ differ by three.
For $p=3$ we can use $u=1$ unless $3\mid s+1$.
In that case take $A=27$ and $b=3$ or $6$. The two possible values of $C=(n+b^2)/27$ are consecutive integers, so we can take $3\nmid C$.
The bound with $d=3$ gives $9n\le27^2$, a contradiction.

### Powers of two

An idoneal $m>64$ cannot be $3$ modulo $4$.
For $m\equiv3\pmod8$, take $(A,b)=(4,1)$ in (1).
For $m\equiv7\pmod8$, take $(8,1)$ or $(8,3)$, choosing the odd value of $C$.
These choices give primitive witnesses since $m>64$.

If $4m$ is idoneal and $m>64$, then $m$ is even.
Descent excludes $m\equiv3\pmod{4}$, and for $m\equiv1\pmod{4}$ the form $[8,4,(m+1)/2]$ is a witness at $4m$.
If $16k>1848$ were idoneal, then $4k$ would be idoneal and $k>64$ would be even.
But $[16,8,k+1]$ is then a witness at $16k$.
Thus an idoneal $n>1848$ divisible by four has $m=n/4\equiv2\pmod{4}$, and $m>462$ is squarefree by the preceding argument.

## AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the proofs, citations and exposition.
AI coding agents assisted with the Lean formalization, testing and writing.
The Lean 4.36.0 kernel checked the formalized results. We used `#print axioms` to audit dependencies and inspected the theorem statements for explicit hypotheses.

## References

1. P. J. Weinberger. [Exponents of the class groups of complex quadratic fields](https://doi.org/10.4064/aa-22-2-117-124). *Acta Arithmetica* 22 (2), 117–124, 1973.
2. Ernst Kani. [Idoneal numbers and some generalizations](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf). *Annales des sciences mathématiques du Québec* 35 (2), 197–227, 2011. Sections 2.2, 2.3 and 2.6, in particular Corollaries 14 and 23.
3. Steven Enamakel. [Completeness of Euler's idoneal numbers under GRH in Lean](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66). 2026. Modules Weinberger.Character, Weinberger.GRH, Weinberger.Large and Weinberger.Statement.
4. The PaperLib contributors. [Formal Papers. PaperLib, number theory](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). 2026. Modules BinaryQuadraticForm/Ambiguous, ModularForms/JacobiTheta/RealTheta, RiemannHypothesis/Generalized and LSeries/GeneralizedRiemannHypothesis.
5. The Tau Ceti contributors. [Tau Ceti. Binary quadratic forms](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/BinaryQuadraticForm). 2026.
6. Joshua Males. [Automorphic Forms and L-functions over the Rationals](https://www.mi.uni-koeln.de/~jmales/topics-in-modular-forms.pdf). MMath thesis, Durham University, Section 8.2.1, Theorem 8.2.3, 2016.
7. Steven Enamakel. [Erdős Problem 985 in Lean](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). 2026. Modules Erdos985.Analytic.Principal and Erdos985.Statement.
8. The mathlib Community. [Mathlib, Lean 4 mathematical library](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). 2026.
9. The Formal Conjectures contributors. [Idoneal completeness](https://github.com/google-deepmind/formal-conjectures/blob/86a2f58a4d7a3a0637d15d5b2ce627592b54b956/FormalConjectures/Wikipedia/IdonealCompleteness.lean). 2026.
