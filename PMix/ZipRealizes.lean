module

public import PMix.ZipConcrete

/-! # Functions invariant under cutting a suspension at its section -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
variable {A X : Type*} {R : RoofMap A}

theorem realizes {G : A × ℝ → X} (h : ∀ p, G (R.deck p) = G p) (p : A × ℝ) :
    G (R.project p).val = G p := by
  suffices ∀ i : ℤ, G ((R.deck^i) p) = G p from this (R.exponent p)
  intro i
  induction i using intSteps with
  | zero => simp
  | succ n ih => rw [R.deck_succ,h,ih]
  | pred n ih =>
    rw [R.deck_sub,← h (R.deck.symm _),Equiv.apply_symm_apply,ih]

end PMix.RoofMap
