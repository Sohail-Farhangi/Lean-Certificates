# The statement and the proof of Theorem 1.1

The [statement for comparison](Palomar/Challenge.lean) is short enough to
read before opening the proof library. Compare it with the [proved
statement](Palomar/Solution.lean). Both have the same name and use only
Lean and Mathlib vocabulary in their types. Neither the finite polynomial
estimate nor a theorem about the spectrum of rank-one maps is a hypothesis.

## What the quantifiers say

There is **one** space, **one** probability measure and **one** map. All
the towers approximate sets for this same measure. Both spectral conclusions
refer to the same operator on the same subspace.

| Requirement in Theorem 1.1 | What Lean proves |
| --- | --- |
| A nonatomic standard probability space | A [standard Borel space](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L83) with a [probability measure](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean#L64). Every positive measurable set contains a measurable subset of strictly intermediate measure. Singletons are null as well. See [Rank](RankOne/Rank.lean). |
| An invertible probability-preserving map | A [measurable equivalence](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean#L178) with [measure preservation](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L44) in both directions. The example is a shift on a compact space of binary arrays. See [Space](RankOne/Space.lean) and [Limit](RankOne/Limit.lean). |
| Ergodicity | The Mathlib predicate [`Ergodic τ μ`](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/Dynamics/Ergodic/Ergodic.lean#L49). The proof passes from fixed vectors to invariant sets in [Ergodicity](RankOne/Ergodicity.lean). |
| Rank one | A single sequence of positive-height towers with positive measurable bases, pairwise disjoint forward levels, heights tending to infinity and masses tending to one. For every measurable set and every positive tolerance, a union of levels approximates the set within that tolerance at **every sufficiently large stage**. See [Windows](RankOne/Windows.lean) and [Rank](RankOne/Rank.lean). |
| The entire space $L^2_0$ | For each complex [$L^2$ vector](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L89), membership in the submodule $H$ is equivalent to its integral vanishing. See [Indicators](RankOne/Indicators.lean). |
| The Koopman operator | $U$ is a surjective complex linear isometry of $H$ and $Uf=f\circ\tau^{-1}$ almost everywhere for every $f\in H$. See [Koopman](RankOne/Koopman.lean). |
| Simple Lebesgue spectrum | A surjective complex linear isometry $W$ from $H$ to one copy of $L^2(\mathbb T,m)$ satisfies $W(Uf)(z)=z\,Wf(z)$ almost everywhere. The coordinate is the inclusion of `Circle` into $\mathbb C$. See [Equivalence](RankOne/Equivalence.lean) and [UnitCircle](RankOne/UnitCircle.lean). |
| An orthonormal orbit basis | For a vector $f$ and a [`HilbertBasis`](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L376) indexed by all integers, $U^k f$ equals the $k$th basis vector for every $k\in\mathbb Z$. Its span is [dense](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L449). |

The links to Mathlib above use the pinned revision. The space has its Borel
sigma algebra, the usual standard probability model modulo null sets.
For the circle, `Measure.haarMeasure ⊤` selects the whole compact group
as the [set of mass one](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/MeasureTheory/Measure/Haar/Basic.lean#L540). The lemma
`RankOne.circle_probability` checks this normalization.

The double arrow in `H ≃ₗᵢ[ℂ] Lp ℂ 2 m` is essential.
A [`LinearIsometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6/Mathlib/Analysis/Normed/Operator/LinearIsometry.lean#L432) has an inverse. Thus the statement rules
out any additional summand on the mean-zero side, and the target contains
the whole circle space with multiplicity one. Lean uses inner products
linear in the second variable, so the Gram identities use that convention
on both sides. The direction of the Koopman action and the multiplier $z$
agree with the manuscript.

[Orbit](RankOne/Orbit.lean) also proves `RankOne.model_iff_orbit` for an
arbitrary complex unitary. In one direction, pull back the Fourier basis.
In the other, send the orbit basis to that basis. The intertwining identity
then holds on a dense span and extends by continuity.

## How the construction works

A base indicator has a constant component. Subtracting its next translate
removes that component. In Fourier coordinates the same subtraction gives
the factor $1-z$. This factor makes it possible to round the finite model
to a single position in each column while keeping control after multiplication
by every earlier tower polynomial.

### 1. Choose positions before heights

Fix $\varepsilon>0$. [Data](RankOne/Data.lean) defines the precise finite
input and [Finite](RankOne/Finite.lean) proves it. There is an integer
$M>0$ such that for every sufficiently large $N$ one can choose positions
$0\le b_j<M$, polynomials $A_j$ of degree less than $M$ and real bounds
$\ell_j$ satisfying

$$
\left|\frac{1}{\sqrt N}\sum_{j=0}^{N-1} A_j(z) w^j\right|
  \le 1+\varepsilon,\qquad
|(1-z)(z^{b_j}-A_j(z))|^2\le \ell_j,\qquad
\sum_j\ell_j\le N\varepsilon
$$

for all $|z|=|w|=1$. Two details matter. The loss bound for a column is
independent of $z$, and the data are chosen before the height. Later one
can substitute $w=z^L$ for the column length $L$.

[Trial](RankOne/Trial.lean) builds decreasing residuals $R_i$ on a finite
torus. It replaces a new residual $A$ by
$A+A(R_i-A)\cos\theta$ using a fresh coordinate. Integration preserves the
mixed moment with $R_i$, and the gain in the second moment is half the
integral of $A^2(R_i-A)^2$. Iterating makes the residual close to one of
the endpoints. The centered drops $(1-p)R_i-R_{i+1}$ then carry almost
unit total squared mass. Their Fourier frequencies retain the label $i$.

[Labels](RankOne/Labels.lean), [Spread](RankOne/Spread.lean) and
[Sample](RankOne/Sample.lean) keep these labels through the finite
packing and quadratic sampling argument. A frequency pair with label $i$
contributes the common factor $z^i$. Its modulus is one. The estimate in
[Modes](RankOne/Modes.lean) is therefore uniform in this second variable.
[Round](RankOne/Round.lean) uses the large average energy to choose one
position per column. The bias term telescopes after multiplication by
$1-z$. The packing, Fourier estimates and sampling bounds used here have
Lean proofs in the [adapted Littlewood modules](OAI/Analysis/Littlewood/).

### 2. Realize the towers and prove that they generate

Write $r_n=2^{-n}$ and take $\varepsilon_n=r_n^4$. The [recipe](RankOne/Recipe.lean)
uses the column length, starting positions and new height

$$
L_n=h_n+M_n+n+2,\qquad
a_{n,j}=1+jL_n+b_{n,j},\qquad h_{n+1}=N_nL_n.
$$

The choice of $N_n$ leaves enough height for the next stage. The extra
space below and above the copies has two uses. It makes larger windows
of the symbolic name constant on a level, and it lets us compute every
fixed finite collection of translated inner products exactly at a late stage.

The space $X=\{0,1\}^{\mathbb Z\times\mathbb N}$ records the times when
each tower starts. Repeat a [finite tower](RankOne/Periodic.lean)
periodically, put the origin at a [uniform random position](RankOne/Average.lean),
and take a [weak limit](RankOne/Limit.lean) along an ultrafilter extending
the tails. Every fixed cutting and separation rule is clopen. These rules
pass to the limit, as does shift invariance. [Tower](RankOne/Tower.lean)
restricts the bases to one invariant set of full measure, so the levels
are disjoint as sets. The remainder has measure at most $2^{-n}$.

To approximate a measurable set, choose disjoint compact subsets of the
set and its complement with small total loss. [Windows](RankOne/Windows.lean)
shows that eventually no level can meet both compact sets. Select the
levels meeting the first. The error is bounded by the compact approximation
loss and the uncovered part of the tower. This proves the required
quantifier order for rank one.

### 3. Put all earlier bases in the same circle space

Define the normalized stage polynomial and its products by

$$
P_n(z)=N_n^{-1/2}\sum_j z^{a_{n,j}},\qquad
Q_{s,n}=\prod_{s\le j<n}P_j,\qquad W_{s,n}=(1-z)Q_{s,n}.
$$

The squared norms of $Q_{s,n}$ and $W_{s,n}$ are one and two. In
[Weighted](RankOne/Weighted.lean), let $V_n$ denote the polynomial obtained
by replacing $z^{b_{n,j}}$ by $A_j(z)$ in $P_n$. The column errors occupy
disjoint frequency intervals even after multiplication by $W_{s,n}$.
Orthogonality and the bound on $\sum_j\ell_j$ give

$$
\|W_{s,n}(P_n-V_n)\|_2^2\le r_n^4.
$$

This is where the construction avoids a factor of $\|Q_{s,n}\|_\infty$.
Since $W_{s,n}$ and $W_{s,n+1}$ have equal norm, [Change](RankOne/Change.lean)
bounds the distance of their absolute values by $3r_n$ in $L^2$.

To retain **mixed** inner products, use the same phase adjustment for every
$s$ at stage $n$. Start with $g_0=1$ and set
$g_{n+1}=g_n |P_n|/P_n$, taking the quotient to be one wherever $P_n=0$.
Then $g_n W_{s,n}$ is Cauchy for each $s$. The common factor cancels from
inner products at a fixed stage. [Target](RankOne/Target.lean) constructs
the limits $v_s$ and proves

$$
\|v_s-g_s(1-z)\|_2\le 6r_s.
$$

### 4. Identify the whole representation

Let $d_s$ be the difference of two consecutive normalized level indicators.
The family of all integer translates of the $d_s$ is total in $L^2_0$.
Indeed, a vector orthogonal to those translates has equal integrals over
the levels of each tower. Its integral over any union of levels is bounded
in modulus by the modulus of its integral over the whole tower. For a mean-zero
vector the latter tends to zero. Approximation by levels then gives zero
integral on every measurable set. See [Total](RankOne/Total.lean).

On the circle, [Cyclic](RankOne/Cyclic.lean) shows that a closed subspace
containing all translates of a vector contains its measurable multiples
whenever the products are in $L^2$. The proof uses trigonometric approximation
for the finite measure with density equal to the squared modulus of that
vector. This permits multiplication of $v_s$ by $z^k/g_s$. Letting $s$
increase gives $z^k(1-z)$ for every $k$. Since $1-z$ vanishes only on a
null set, a second application gives the entire Haar space.
See [Dense](RankOne/Dense.lean).

[Link](RankOne/Link.lean) and [Gram](RankOne/Gram.lean) now identify
the Gram matrix of the translates of the $d_s$ with that of the translates
of the $v_s$. The [extension argument](RankOne/Extension.lean) works even
when there are linear dependencies. Totality on the probability space
extends the isometry to all of $L^2_0$. Totality on the circle makes its
closed range the whole target. [Equivalence](RankOne/Equivalence.lean)
proves intertwining first on the generating family and then everywhere.
[UnitCircle](RankOne/UnitCircle.lean) transfers the construction from
$\mathbb R/\mathbb Z$ to the complex unit circle and verifies the multiplier.

## Scope relative to the manuscript

The certificate proves Theorem 1.1 with no additional hypotheses.
It uses the weighted estimate needed for the level differences, with a
free tolerance and extra spacer margins. It does not claim all the
quantitative bounds of Proposition 2.1 for its prescribed value of $M$.
The phase argument constructs the unitary directly, in place of identifying
the maximal spectral type by a separate limiting-measure calculation.

The certificate covers the probability-space theorem. The infinite-measure
variant, the separate extremal problem for idempotents, and the historical
and priority claims in the introduction are outside its scope.
