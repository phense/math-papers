# Euler's 65 Idoneal Numbers under Dirichlet GRH

Peter Hense · 2026-12-12

## Abstract

Under the generalized Riemann hypothesis for Dirichlet $L$-functions, we prove in Lean 4 that the 65 integers on Euler's list are exactly the positive integers $n$ for which every ideal class of the order of discriminant $-4n$ has square one.
We also prove the equivalent classification by the absence of representations $n=ab+bc+ca$ with $0<a<b<c$.
For every $n\ge10^8$ we construct a forbidden triple from a small split prime whose existence follows from Enamakel's theorem under GRH.
For $n<10^8$ a search through 1848 and a sieve with 29 moduli suffice without GRH.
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

For every $n\ge10^8$, GRH guarantees an odd prime $p<\sqrt n$ for which $-n$ is a nonzero square modulo $p$.
Such a prime yields a triple and an ideal class whose square is nontrivial.
The finite proof for $n<10^8$ requires no GRH.

Weinberger's result concerns imaginary quadratic fields [1].
Kani deduces the classification of idoneal numbers, including those for which $-4n$ is nonfundamental [2].
For example, the entry $n=16$ corresponds to $\mathbb Z[4i]$, of discriminant $-64$, inside $\mathbb Z[i]$.

Enamakel proved the equivalence of conditions 1 and 3 under GRH in Lean [3].
We use his split-prime theorem and give a separate finite proof by kernel reduction with `decide +kernel`.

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
It finds no triple.
Thus both conditions hold for every entry, and any omitted integer in this range fails both.

### A sieve for the remaining integers below $10^8$

Fix a modulus $A$ and an integer $b$ with $0<2b<A$ and $\gcd(A,2b)=1$.
Every integer in the progression

$$
n\equiv-b^2\pmod{A},\quad n\ge A^2
$$

has a witness.
Indeed $C=(n+b^2)/A$ is integral and strictly greater than $A$, and the first two coefficients already have gcd one.
For example, $1849\equiv-1\pmod{5}$ gives the form $[5,2,370]$.

We use the 29 odd primes from 3 through 113 as moduli. The certificate checks coprimality directly.
For each $A$ the kernel computes a mask with a bit at every residue $-b^2\bmod A$ admitted by the test.
If $T$ holds $2^k$ copies of the period, the bitwise union of $T$ and its left shift by $A2^k$ holds twice as many.
After $20-\lfloor\log_2 A\rfloor$ doublings there are at least $2^{20}$ positions.

For a block starting at $s$, position $i$ represents $n=s+i$.
If $s<A^2$ we prepend $A^2-s$ zero bits.
Otherwise we discard the first $(s-A^2)\bmod A$ positions to align the periods.
The lemma `excluded` proves that a set bit in the union over $A$ rules out idoneality at $s+i$.
A zero bit carries no information about idoneality.

The kernel checks that all of the first $10^6$ bits are set in each block starting at

$$
s=1849+j\cdot10^6,\quad 0\le j<100.
$$

These blocks cover $1849\le n<10^8$.
The resulting theorem `classification` has no analytic hypothesis.

## Split primes for $n\ge10^8$

We use Dirichlet GRH in the form that each zero in the open critical strip of every Dirichlet $L$-function has real part $1/2$.
For the analytic theorem we need

$$
L(s,\chi)\ne0\quad\text{if}\quad
\mathrm{Re}(s)>1/2\quad\text{and}\quad(\chi\ne1 \text{ or } s\ne1).
$$

For a nonprincipal character this includes $s=1$.
The lemma `nonvanishing_of_grh` applies the two corresponding nonvanishing theorems from PaperLib [4].

**Proposition 3 (Enamakel [3]).** Under this nonvanishing hypothesis, every integer $n\ge10^8$ admits an odd prime $p$ such that

$$
p\nmid n,\quad p^2<n,\quad -n\text{ is a square modulo }p.
$$

The imported theorem `Weinberger.exists_split_prime_of_GRH` uses estimates for sums of the von Mangoldt function weighted by $1-m/x$, at $x=\lfloor\sqrt n\rfloor$ [3, 6].
It applies to all positive integers in this range, including those with square factors.

*Completion of the proof of Theorem 1.* Choose a square root of $-n$ modulo $p$.
It is nonzero since $p\nmid n$.
Of the two opposite roots, one has a representative $b$ with $0<2b<p$.
As $p$ is prime, $\gcd(p,2b)=1$.
Put $C=(n+b^2)/p$. Since $n>p^2$, we have $C>p$.
The primitive form $[p,2b,C]$ satisfies (1), and the three integers

$$
b,\quad p-b,\quad (n+b^2)/p-b
$$

are positive, strictly increasing and have sum of pairwise products $n$.
Thus every $n\ge10^8$ fails conditions 2 and 3. Since $\max E=1848$, it also fails condition 1.
The finite verification covers all $n<10^8$.

## Lean verification

The package uses Lean 4.36.0 and pins the same Mathlib revision for PaperLib and the split-prime theorem [7].
The definitions of the ternary condition and the known list come from `Weinberger.Statement`, which reproduces the statement in Formal Conjectures [3, 8].
We prove that the set obtained from $E$ equals the imported finite set.
Applying `completeness_of_grh` to a proof of GRH gives a term of type `Idoneal.IdonealCompletenessStatement`.

| Conclusion | Lean theorem in `MathPapers.EulerIdonealNumbers` |
| --- | --- |
| Order criterion | `idoneal_iff_pic` |
| Finite classification | `classification` |
| Reduced forms under GRH | `classification_of_grh` |
| Picard groups under GRH | `pic_iff_of_grh` |
| Triples under GRH | `triples_classification_of_grh` |

Run the following commands in `07-euler-idoneal-numbers/lean`.

```sh
lake build
lake env lean checks/Audit.lean
bash checks/replay.sh
```

The audit covers all 27 public theorems and the two imported inputs. The script replays each module in a separate process using Lean's `replayFromImports`.
The length and distinctness checks use no axioms.
The other 20 theorems outside `Unconditional` and the imported split-prime theorem use only the three standard axioms.
The dependency graph omits `Weinberger.Compute`, whose finite checks use `native_decide` [3].

The five theorems in `Unconditional` apply PaperLib's Dirichlet GRH declaration.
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
3. Steven Enamakel. [Completeness of Euler's idoneal numbers under GRH in Lean](https://github.com/senamakel/weinberger-grh/tree/5d3c42b16ab217a82fcfe74e75cd7ddc65ce7c66). 2026. Modules Weinberger.Large and Weinberger.Statement.
4. The PaperLib contributors. [Formal Papers. PaperLib, number theory](https://github.com/google-deepmind/formal-papers/tree/5db6070952aefa02768874818dcfe51087ffacb2/PaperLib/NumberTheory). 2026. Modules BinaryQuadraticForm/Ambiguous, RiemannHypothesis/Generalized and LSeries/GeneralizedRiemannHypothesis.
5. The Tau Ceti contributors. [Tau Ceti. Binary quadratic forms](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/BinaryQuadraticForm). 2026.
6. Steven Enamakel. [Erdős Problem 985 in Lean](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba). 2026. Analytic estimates and Erdos985.Statement.
7. The mathlib Community. [Mathlib, Lean 4 mathematical library](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). 2026.
8. The Formal Conjectures contributors. [Idoneal completeness](https://github.com/google-deepmind/formal-conjectures/blob/86a2f58a4d7a3a0637d15d5b2ce627592b54b956/FormalConjectures/Wikipedia/IdonealCompleteness.lean). 2026.
