module

public import NilBohr.SimultaneousReturns
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The nilsystem class in Section 4

The class consists of systems conjugate to left translations on compact
quotients by discrete subgroups of finite-dimensional nilpotent real Lie
groups. Connectedness and simple connectedness are not imposed. The two
reverse implications from finite-stage recurrence and the forward theorem
on neighborhoods remain explicit inputs to the final proposition.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace
open scoped Manifold ContDiff

/-- A finite-dimensional nilpotent real Lie group with a discrete cocompact
subgroup and a translating element. No normality of the subgroup is needed. -/
structure Nilrotation where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dimension : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [nilpotent : Group.IsNilpotent G]
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G

attribute [instance] Nilrotation.norm Nilrotation.space Nilrotation.dimension
  Nilrotation.group Nilrotation.top Nilrotation.hausdorff Nilrotation.secondCountable
  Nilrotation.charts Nilrotation.lie Nilrotation.nilpotent Nilrotation.discrete
  Nilrotation.cocompact

/-- Nilsystems of arbitrary finite nilpotency class, up to conjugacy. -/
def IsNil : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- The return-neighborhood statement for actual nilrotations is equivalent
to the indicated implication for all arithmetically recurrent sets. -/
theorem nil_return_duality :
    Theorem41 IsNil ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise IsNil S) :=
  theorem41_iff

/-- The finite-stage reverse characterizations may be given by local witnesses.
Each arithmetic neighborhood contains a point return set and a multiple return
set, possibly in different minimal systems. -/
def HasPointModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (x : X) (U : Set X),
        IsOpen U ∧ x ∈ U ∧ returnTimes T x U ⊆ specialNeighborhood P ε

/-- Local multiple-return models for arithmetic neighborhoods. -/
def HasMultipleModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (U : Set X) (ℓ : ℕ),
        IsOpen U ∧ U.Nonempty ∧ 0 < ℓ ∧ multipleReturns T U ℓ ⊆ specialNeighborhood P ε

variable {K : SystemClass} {S : Set ℕ}

/-- Reverse implication from a single-stage point model of each arithmetic test. -/
theorem arithmetic_of_pointwise (models : HasPointModels K) (hr : Pointwise K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, x, U, hU, hx, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hd, hdU⟩ := hr X T hK hT x U hU hx
  exact ⟨d, hd, hdS, (hsub ⟨hd, hdU⟩).2⟩

/-- Reverse implication from a single-stage multiple model of each arithmetic test. -/
theorem arithmetic_of_multiple (models : HasMultipleModels K) (hr : Multiple K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, U, ℓ, hU, hx, hℓ, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hdU⟩ := hr X T hK hT U hU hx ℓ hℓ
  exact ⟨d, hdU.1, hdS, (hsub hdU).2⟩

/-- Proposition 4.2 for Lie nilsystems, conditional on the three indicated
finite-stage neighborhood theorems. -/
theorem nil_proposition_4_2 (h41 : Theorem41 IsNil) (hp : HasPointModels IsNil)
    (hm : HasMultipleModels IsNil) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) := by
  have hp' : NilBohrRecurrent S ↔ Pointwise IsNil S :=
    ⟨theorem41_iff.mp h41 S, arithmetic_of_pointwise hp⟩
  have hm' : NilBohrRecurrent S ↔ Multiple IsNil S :=
    ⟨multiple_of_theorem41 h41, arithmetic_of_multiple hm⟩
  exact proposition_4_2 hp' (hp'.symm.trans hm')

end NilBohr.NilSystems
