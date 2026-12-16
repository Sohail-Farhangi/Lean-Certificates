module

public import Katznelson.Character

/-! Compact metrizable systems and the finite-open-cover obstruction. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set

/-- A system is given by all its integer powers. The inverse power is part of
the data, and the group law forces it to be the genuine inverse. -/
structure System (X : Type) [TopologicalSpace X] where
  run : ℤ → X → X
  zero : ∀ x, run 0 x = x
  add : ∀ i j x, run (i + j) x = run i (run j x)
  cont : ∀ i, Continuous (run i)

namespace System
variable {X : Type} [TopologicalSpace X] (T : System X)

instance : CoeFun (System X) (fun _ => ℤ → X → X) := ⟨run⟩

@[simp] theorem cancel (i : ℤ) (x : X) : T (-i) (T i x) = x := by
  rw [← T.add, neg_add_cancel, T.zero]

@[simp] theorem cancel' (i : ℤ) (x : X) : T i (T (-i) x) = x := by
  rw [← T.add, add_neg_cancel, T.zero]

theorem commute (i j : ℤ) (x : X) : T i (T j x) = T j (T i x) := by
  rw [← T.add, add_comm, T.add]

def homeo (i : ℤ) : X ≃ₜ X where
  toFun := T i
  invFun := T (-i)
  left_inv := T.cancel i
  right_inv := T.cancel' i
  continuous_toFun := T.cont i
  continuous_invFun := T.cont (-i)

def Minimal : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i, T i x ∈ U

def Invariant (A : Set X) : Prop :=
  ∀ i : ℤ, MapsTo (T i) A A

def Restricted (A : Set X) (ha : T.Invariant A) : System A where
  run i x := ⟨T i x,ha i x.property⟩
  zero x := Subtype.ext (T.zero x)
  add i j x := Subtype.ext (T.add i j x)
  cont i := ((T.cont i).comp continuous_subtype_val).subtype_mk _

end System
end Katznelson
end
