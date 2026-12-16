module

public import NilBohr.DiagonalSaturation

/-! # Pairwise recurrence along the fibers of a factor -/

@[expose] public section
namespace NilBohr

variable {X Y : Type} [TopologicalSpace X]

/-- Every visit to a neighborhood of a point in the same fiber, along any
positive power, is a set of topological recurrence of every finite order. -/
def FiberRecurrence (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ x y : X, π x = π y → ∀ U : Set X, IsOpen U → y ∈ U → ∀ q : ℕ, 0 < q →
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
      (R : Z ≃ₜ Z), ForwardMinimal R → ∀ V : Set Z, IsOpen V → V.Nonempty →
        ∀ ℓ : ℕ, ∃ n ∈ multipleReturns R V ℓ, T^[q*n] x ∈ U

end NilBohr
