module

public import Sharp.Recurrence

/-! # From natural-number recurrence to integer actions -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : Type} [AddGroup G]

def Action.equiv (S : Action G μ) (g : G) : X ≃ᵐ X where
  toFun := S.T g
  invFun := S.T (-g)
  left_inv x := by rw [← S.add, neg_add_cancel,S.zero]
  right_inv x := by rw [← S.add, add_neg_cancel,S.zero]
  measurable_toFun := (S.mp g).measurable
  measurable_invFun := (S.mp _).measurable

theorem Action.iter (S : Action ℤ μ) (n : ℕ) : (S.T 1)^[n] = S.T (n:ℤ) := by
  induction n with
  | zero => ext; simp [S.zero]
  | succ n ih =>
    ext x
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ,S.add]

def times (R : Set ℕ) : Set ℤ := (fun n : ℕ => (n:ℤ)) '' R

theorem Nice.integer {R : Set ℕ} {s : ℝ} (h : Nice R s) : GroupNice (times R) s := by
  intro X m st μ pm S A ha hp u hu F hf
  have hF := hf.preimage (f := fun n : ℕ => (n:ℤ)) (by
    intro n _ k _ hn
    change (n:ℤ) = (k:ℤ) at hn
    exact_mod_cast hn)
  obtain ⟨r,hr,hr',e⟩ := h μ (S.equiv 1) (S.mp 1) A ha hp u hu _ hF
  refine ⟨r,⟨r,hr,rfl⟩,hr',?_⟩
  change u < corr μ A (S.T (r:ℤ))
  rw [← S.iter]
  exact e

end Sharp
