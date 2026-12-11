# Euler's 65 Idoneal Numbers under Dirichlet GRH

Peter Hense · 2026-12-12

## Abstract

Under the generalized Riemann hypothesis for Dirichlet $L$-functions, we prove in Lean 4 that the 65 integers on Euler's list are exactly the positive integers $n$ for which every ideal class of the order of discriminant $-4n$ has square one.
We also prove the equivalent classification by the absence of representations $n=ab+bc+ca$ with $0<a<b<c$.
Pairing the powers $p^{2j}$ and $p^{2j+1}$ in a weighted prime sum gives a lower bound for the weight of split primes.
This bound excludes every $n\ge34^4=1336336$.
For smaller $n$ the Lean kernel verifies the list by reduction without GRH.
The proof with GRH as a hypothesis uses only standard Lean axioms.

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

For $n\ge34^4$ the analytic argument produces an odd prime $p<\sqrt n$ for which $-n$ is a nonzero square modulo $p$.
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

**Theorem 3.** Assume Dirichlet GRH. For integers $t\ge34$ and $1\le n<(t+1)^4$,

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

We use the following two formalized estimates under GRH for integers $x\ge1$ [3, 6].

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

This proves Theorem 3.

*Completion of the proof of Theorem 1.* For $n\ge34^4$ let $t=\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor$.
Then $t^4\le n<(t+1)^4$.
Since $W_n(t^2)>0$ by Theorem 3, there is an odd prime $p<t^2$ with $p\nmid n$ and $(-n/p)=1$.
Choose a root $b$ of $-n$ modulo $p$ with $0<2b<p$.
As $p$ is prime, $\gcd(p,2b)=1$.
Put $C=(n+b^2)/p$. Since $n>p^2$, we have $C>p$.
The primitive form $[p,2b,C]$ satisfies (1).
The integers $b,p-b,C-b$ are positive, strictly increasing and have sum of pairwise products $n$.
This excludes every $n\ge34^4$. Section 3 covers all smaller $n$.

The rounded choice of $t$ cannot give $W_n(t^2)>0$ for every $n>1848$.
For $n=2335$ we get $t=6$, and `rounding_example` proves $W_{2335}(36)=0$.
The next prime, $37$, yields $2335+12^2=37\cdot67$ and hence the triple $(12,25,55)$.

## Lean verification

The package pins Lean 4.36.0 and a common Mathlib revision for all dependencies [7].
The definitions of the ternary condition and the known list come from `Weinberger.Statement`, which reproduces the statement in Formal Conjectures [3, 8].
We prove that the set obtained from $E$ equals the imported finite set.
Applying `completeness_of_grh` to a proof of GRH gives a term of type `Idoneal.IdonealCompletenessStatement`.

Run the following commands in `07-euler-idoneal-numbers/lean`.

```sh
lake build
lake env lean checks/Audit.lean
bash checks/replay.sh
```

The audit covers 38 public theorems, both character sum estimates and the GRH declaration.
The script replays each module in a separate process.
The length and distinctness checks use no axioms.
The other 28 theorems outside `Unconditional` and both imported estimates use only the three standard axioms.

Theorem 3 is `splitWeight_lower` in `EulerIdonealNumbers.Riesz`.
The analytic proof imports no finite sieve.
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

## AI-Assistance Disclosure

Peter Hense is the sole author and takes responsibility for the proofs, citations and exposition.
AI coding agents assisted with the Lean formalization, testing and writing.
The Lean 4.36.0 kernel independently checked the proofs, and `#print axioms` identified their assumptions.

## References

1. P. J. Weinberger. [Exponents of the class groups of complex quadratic fields](https://doi.org/10.4064/aa-22-2-117-124). *Acta Arithmetica* 22 (2), 117–124, 1973.
2. Ernst Kani. [Idoneal numbers and some generalizations](https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/idoneal-f.pdf). *Annales des sciences mathématiques du Québec* 35 (2), 197–227, 2011. Theorem 22 and Corollary 23.
3. Steven Enamakel. [Completeness of Euler's idoneal numbers under GRH in Lean](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66). 2026. Modules Weinberger.Character, Weinberger.GRH, Weinberger.Large and Weinberger.Statement.
4. The PaperLib contributors. [Formal Papers. PaperLib, number theory](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). 2026. Modules BinaryQuadraticForm/Ambiguous, RiemannHypothesis/Generalized and LSeries/GeneralizedRiemannHypothesis.
5. The Tau Ceti contributors. [Tau Ceti. Binary quadratic forms](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/BinaryQuadraticForm). 2026.
6. Steven Enamakel. [Erdős Problem 985 in Lean](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). 2026. Modules Erdos985.Analytic.Principal and Erdos985.Statement.
7. The mathlib Community. [Mathlib, Lean 4 mathematical library](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). 2026.
8. The Formal Conjectures contributors. [Idoneal completeness](https://github.com/google-deepmind/formal-conjectures/blob/86a2f58a4d7a3a0637d15d5b2ce627592b54b956/FormalConjectures/Wikipedia/IdonealCompleteness.lean). 2026.
