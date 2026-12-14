module

public import NilBohr.FiberLifting

/-! # Finite sums in the return times of a pair -/

@[expose] public section
namespace NilBohr

def FiniteSumsTo {X : Type} [TopologicalSpace X] (T : X → X) (x y : X) : Prop :=
  ∀ U : Set X, IsOpen U → y ∈ U → ∀ n : ℕ,
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧
      ∀ s : Finset (Fin n), s.Nonempty → T^[∑ i ∈ s, w i] x ∈ U

end NilBohr
