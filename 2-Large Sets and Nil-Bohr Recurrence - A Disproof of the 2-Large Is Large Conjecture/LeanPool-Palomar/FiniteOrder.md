# From dynamical cubes to Lie nilsystems

[Version 4, Theorem 4.3](https://arxiv.org/pdf/2610.16605v4#page=17) concerns the linear family $0,n,\ldots,\ell n$ and one open set. The paper cites [Glasscock et al., Theorem A](https://arxiv.org/pdf/2511.02080#page=3), which allows essentially distinct polynomials and different open sets. The Lean argument for the linear case passes through recurrence of pairs in the same fiber. The finite-order theorem ensures that Lie nilsystem factors separate every pair that fails a cube test.

For a minimal homeomorphism $T$ of a nonempty compact metrizable space $X$, write

$$
Q^r(X)=\overline{\left\{\left(T^{\sum_{i\in s}n_i}x\right)_{s\subseteq\{1,\ldots,r\}}:
 x\in X,\ n\in\mathbb Z^r\right\}}.
$$

`Face.Rel T r x y` means that the configuration with $x$ at the empty vertex and $y$ elsewhere belongs to $Q^r(X)$. In `NilBohr.HKM`, a witness `H : FiniteOrder T d` includes $d\ge 1$ and the implication

$$
(x,y,\ldots,y)\in Q^{d+1}(X)\quad\Longrightarrow\quad x=y.
$$

The target `FiniteOrderInput NilSystems.IsNil` asks for a countable inverse limit of Lie nilsystems. This is the minimal case of [Host–Kra–Maass, Theorem 1.2, (2) ⇒ (3)](https://arxiv.org/pdf/0905.3098#page=4). Their dimension parameter is $d+1$ here. The Lean target omits the step bound, although `Motions.lower_final` proves the bound for the groups used in the construction. Host, Kra and Maass use an invariant measure and ergodic structure theory in the passage to nilsystems. The formalization constructs the groups from topological cubes.

## The top structure group

The single exceptional vertex condition gives distality (`distal_of_order`). In the pointwise closure of a group of coordinatewise powers of $T$, distality forces every idempotent to be the identity. Applying the compact semigroup argument to a principal left ideal gives inverses (`Distal.inverse`). This permits one to undo a limiting change of coordinates even when the limit map lacks continuity. Normalizing the lower faces of a corner in succession gives completion, with uniqueness in dimension $d+1$ (`HKMCorners`). The same argument gives concatenation along a common face (`Adjacent.glue`).

Let $\pi:X\to Y$ identify precisely the pairs in `Face.Rel T d`. If $\pi x=\pi y$, take a $d$-cube constant at $x$ except for $y$ at its top. Prescribe the opposite face to be constant at $z$ except for its unknown top $w$. Unique completion determines $w$ for every $z$. The resulting map $z\mapsto w$ is continuous, commutes with $T$, and takes $x$ to $y$ (`HKMTransport`). These maps form a compact abelian group $A$ (`FiberGroup H`) acting simply transitively on each fiber. Translating the vertices of a $d$-cube independently by elements of $A$ preserves cubicality. For a $(d+1)$-cube the theorem `modify_iff` gives the precise condition on the translations, namely

$$
\sum_s(-1)^{d+1-|s|}a_s=0.
$$

## Lifting translations

The group $G$ (`Motions H`) consists of homeomorphisms which, together with their inverses, preserve cubes when applied to a single codimension-one face. It suffices to test whether $[v,g\circ v]$ is a cube for each $d$-cube $v$, for both $g$ and $g^{-1}$ (`HKMShortTest`). Commutators of operations supported on two faces are supported on their intersection. Using distinct directions in a $(d+1)$-cube leaves a single vertex, so uniqueness gives nilpotence of class at most $d$.

Suppose $A$ admits an additive local chart from a finite-dimensional real vector space (`LieFiber H`). The main point is that a small translation of $Y$ lifts to a small translation of $X$. First one obtains a continuous lift $\varphi$ near the identity by extending a local logarithm of fiber displacements and taking coordinatewise maxima (`HKMMaxima`, `HKMSection`). For a $d$-cube $v$, the configuration $[v,\varphi\circ v]$ projects to a cube. There is a unique $\rho(v)\in A$ which repairs its top vertex. This discrepancy varies continuously, is uniformly small, and adds under concatenation.

The correction follows the strategy of [Gutman–Manners–Varjú, §4](https://arxiv.org/pdf/1605.08948#page=30). For dynamical cubes there is a direct proof of the small cocycle assertion. Take local logarithms, restrict to cubes of actual powers of $T$, and apply Gottschalk–Hedlund in one direction. Normalize all transfer functions to have zero mean for the same invariant mean, obtained by an ultralimit of orbit averages. Uniqueness of this normalization preserves the cocycle identities in the remaining directions. Induction and continuity give $\rho(v)=\sum_s(-1)^{d-|s|}f(v_s)$ with $f$ continuous and small. For real values, `cube_transfer` gives the bound $2^d\|\rho\|_\infty$. By the signed sum criterion, $x\mapsto f(x)\cdot\varphi(x)$ passes the translation test (`TopFactor.lift`).

## Recognition and approximation

The homomorphism of translation groups is continuous and open. Its kernel agrees **locally** with the central copy of $A$. Indeed, descending the lower central series reduces the problem to a small kernel element $g$ with $[g,T]=a\in A$. The displacement of $g$ at $T^nx$ differs from its displacement at $x$ by $na$. The absence of small subgroups forces $a=0$. Normalizing a lift at one point gives a continuous local section. These are the data of `TopFactor.extension`.

When every successive structure group has a local chart (`LieTower H`), induction gives open orbits and discrete stabilizers. Since $T\in G$, minimality implies transitivity. Evaluation identifies $X$ with $G/\Gamma$ for a discrete cocompact stabilizer $\Gamma$. The local extensions give Euclidean charts and contracting local square roots on $G$. With the lattice, these satisfy the hypotheses of `NilSystems.Components.recognize`, which supplies a compatible real Lie group structure. Under the identification, $T$ acts by left translation (`LieTower.isNil`).

For approximation one needs the Lie factors to refine each other. In `vertical_quotient`, dividing the top group by the common kernel of finitely many characters gives a Lie fiber. In `horizontal_quotient`, a quotient of the base can be propagated through a Lie fiber when the factor square lifts fibers and the new quotient is injective on each original fiber. The key to preserving a previously selected Lie tower factor $p$ is `LieTower.compatibility`. If all nonnegative powers of $g$ are sufficiently small, then $p(gx)=p(x)$ for every $x$. Inductively the points $p(g^n x)$ lie in a single top fiber. Their displacements have vanishing higher differences by `powers_cube` and `modify_iff`. Repeated differencing and the absence of small subgroups make these displacements constant. Thus small subgroup quotients can preserve $p$ exactly, as required for the successive refinements in `presentation_of_step`.

## Passing to an inverse limit

In [HKMFinite](NilBohr/HKMFinite.lean), `PartialTower H k` requires Lie structure groups at the first $k$ levels counting down from the top. The operation `PartialTower.improve` takes a quotient by a compact group of motions in any prescribed identity neighborhood. It makes one more structure group Lie. At the first step, choose finitely many continuous characters whose common kernel is small. At each subsequent step, apply the induction hypothesis to the base and lift its small group through the top Lie fiber using `TopFactor.carry`. The lifted group commutes with the dynamics and projects injectively onto the chosen group. This verifies the two requirements of the horizontal quotient argument.

The lemma `refine_tower` iterates the operation while keeping a prescribed Lie tower factor and keeping the kernel inside a chosen open neighborhood of the diagonal. Requiring the kernel diameters to tend to zero gives separation. Compactness gives a point above every compatible sequence. This proves `HKM.finite_order`.

In [HKMMaximal](NilBohr/HKMMaximal.lean), the order may grow at every stage. Use a decreasing family of open neighborhoods of the intersection of all the cube relations. Compactness puts a sufficiently high order relation inside each such neighborhood. The same refinement gives a sequence of Lie factors separating exactly the pairs outside that intersection. Its inverse limit is the maximal pro-nilfactor. The proof also gives `HKM.flatten` and `HKM.arithmetic_iff_pro` for minimal systems.

## Why the maps commute

The sentence before Theorem 4.3 asks for the maximal factor to have all other pro-nilfactors as factors. In [HKMCoalescent](NilBohr/HKMCoalescent.lean) this condition is `UniversalFactor`. The usual stronger-looking condition in `MaximalProFactor` also requires the maps from $X$ to commute. The lemma `universal_iff` proves their equivalence here.

The intervening argument uses coalescence, the injectivity of every surjective endomorphism. Compare [Gutman and Lian, Theorem 3.1](https://arxiv.org/pdf/2107.03566#page=13). In the Lean proof let $f(x)=f(y)$, and suppose that the configuration with one exceptional vertex $x$ and all others equal to $y$ is an $n$-cube. The face orbit description allows us to attach the image of this cube under $f$ as its opposite layer. That layer is constant. Glue on the constant $y$ layer to get an $(n+1)$-cube with the same single exception. Starting at dimension zero and using finite order gives $x=y$.

For the canonical quotient $p_n$ at any finite order, universality supplies a factor map from the candidate maximal factor to the quotient. Its composite with the original projection descends through $p_n$, since the quotient has finite order. The resulting self-map of the quotient is injective by coalescence. Thus the original projection identifies only pairs identified by every $p_n$. The finite-sums description and the return-neighborhood theorem now imply the required commuting factorization for every pro-nilfactor.
