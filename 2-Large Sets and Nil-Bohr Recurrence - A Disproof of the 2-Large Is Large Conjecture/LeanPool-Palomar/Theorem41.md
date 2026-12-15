# Theorem 4.1 in Lean

The entry point is `NilBohr.Malcev.nil_return` in `NilBohr/NilReturn.lean`. The paper-facing statement is `NilBohr.Paper.theorem_4_1`. For a nilrotation $T$, a point $x$ and an open neighborhood $U$ of $x$, the proof finds $m\ge 1$, special generalized polynomials $P_1,\ldots,P_m$ and $\varepsilon>0$ such that

$$
\{n\ge 1 \mid \max_{1\le i\le m}\operatorname{dist}(P_i(n),\mathbb Z)<\varepsilon\}
\subseteq \{n\ge 1 \mid T^n x\in U\}.
$$

The left-hand sets generate `Arithmetic.arithmeticFilter`. It therefore suffices to prove convergence of $T^n x$ to $x$ along this filter. The statement in `Paper.lean` assumes minimality. The proof of `Components.returns` works at every point without that assumption.

## Reduction to a polynomial orbit

At $x=b\Gamma$ put $a=b^{-1}gb$, where $g$ translates on the left. Compactness of $G/\Gamma$ and openness of the identity component give $q>0$ and $c\in\Gamma$ with $a^qc^{-1}\in G^\circ$. The sequence

$$
u(n)=(a^q)^n c^{-n}
$$

lies in $G^\circ$ and represents the required subsequence after translation by $b$. Its successive differences $u(n+1)u(n)^{-1}$ and their iterates involve commutators of increasing depth, so some iterate is identically $1$. The test $n/q$ forces divisibility by $q$ on a filter neighborhood. Rescaling all the other tests then gives `NilSystems.tendsto_of_subsequence` (`NilCoordinates.lean`).

In `connected_return`, `cover_roots` supplies a simply connected covering group with the pulled-back lattice and a contracting local square root. The cover is constructed from paths modulo contractible loops. The lemma `global_inj` proves injectivity of squaring there. The polynomial sequence lifts by recursively lifting its differences and reconstructing it from its initial value (`PolynomialOrbit.lift`).

## The lattice induction

Write $u$ and $\Gamma$ for the lifted sequence and lattice. The main assertion `lifted` in `MalcevInduction.lean` produces $\gamma_n\in\Gamma$ such that $u(n)\gamma_n\to 1$ along the arithmetic filter. The lattice is finitely generated. For an infinite lattice, `Hirsch.surjection` gives an epimorphism to $\mathbb Z$, and `Hirsch.bounded` bounds the number of successive kernels. In the finite case the ambient group is compact and `compact_trivial` makes it trivial.

The epimorphism extends to a continuous real homomorphism $f$ by averaging bounded increments (`extend_lattice`). A one-parameter subgroup $\sigma$ satisfies $f\sigma=\mathrm{id}$ and $\sigma(1)\in\Gamma$ (`adapted`). Choose an integer $z(n)$ with $f(u(n))+z(n)\to0$. The next orbit, in $\ker f$, comes from

$$
v(n,t)=\sigma(f(u(n))+t)^{-1}u(n)\sigma(t).
$$

The key point is to **keep $t$ independent of $n$**. The group property of polynomial maps (`Leibman.lean`) gives polynomiality in both variables, and $v(0,t)=1$ for every $t$.

The invariant `Test` compares evaluations at $n$ and at $0$ with identical auxiliary integers. Scalar terms have the paired form $p(n)Z(n)$ and $p(0)Z(n)$, where $Z$ agrees locally with an integer linear combination of $1$ and rounded special expressions. These coefficients are closed under multiplication by `Germ.mul` in `RoundedProducts.lean`. The difference admits an integer correction by `Expansion.sub`. Discrete antidifferencing proves `Test.adjoin`, allowing $t=z(n)$ at the next step.

If the induction supplies $\eta_n\in\Gamma\cap\ker f$ with $v(n,z(n))\eta_n\to1$, then `lift_kernel` takes $\gamma_n=\sigma(z(n))\eta_n$. Indeed,

$$
u(n)\gamma_n=\sigma(f(u(n))+z(n))\,v(n,z(n))\eta_n\longrightarrow 1.
$$

Passing to cosets removes the correction.

## Checking the result

```lean
import NilBohr.NilReturn
#check NilBohr.Malcev.nil_return
#print axioms NilBohr.Malcev.nil_return
```

The axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.
