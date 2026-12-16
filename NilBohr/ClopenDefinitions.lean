module

public import NilBohr.Definitions
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Clopen

/-!
# Minimal systems and finite clopen covers

Multiple returns use a forward orbit segment, which is equivalent to a
nonempty intersection of forward images for a homeomorphism.
-/

@[expose] public section

namespace NilBohr

/-- Definition 1.2 for any finite number of colors. -/
def RLarge (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- Every positive orbit meets every nonempty open set. -/
def ForwardMinimal {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ T^[n] x ∈ U

/-- A positive common difference for a length-ℓ+1 orbit segment in U. -/
def multipleReturns {X : Type*} (T : X → X) (U : Set X) (ℓ : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ x : X, ∀ j : ℕ, j ≤ ℓ → T^[j * d] x ∈ U}

/-- The dynamical condition in Proposition 4.4. The covering sets need not be disjoint. -/
def ClopenRecurrence (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
    ∀ U : Fin r → Set X, (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∀ ℓ : ℕ, 0 < ℓ → ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty

end NilBohr
