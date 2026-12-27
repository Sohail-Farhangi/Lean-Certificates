module
public import Witness.Core

/-! The one-variable convention of Definition 2.1. No rational-coefficient or
continuity assumption is placed on the factor in the ideal rule. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

abbrev Time := ℤ → ℤ
def lin {k : ℕ} (a : Fin k → ℝ) (p : Fin k → Time) (n : ℤ) : ℝ :=
  ∑ i, a i * p i n

inductive GP : Time → Prop
  | const (z : ℤ) : GP (fun _ => z)
  | var : GP id
  | add {p q} : GP p → GP q → GP (fun n => p n + q n)
  | neg {p} : GP p → GP (fun n => -p n)
  | mul {p q} : GP p → GP q → GP (fun n => p n * q n)
  | floor {k : ℕ} (a : Fin k → ℝ) (p : Fin k → Time) :
      (∀ i, GP (p i)) → GP (fun n => ⌊lin a p n⌋)

inductive Admissible : Time → Prop
  | zero : Admissible (fun _ => 0)
  | var : Admissible id
  | add {p q} : Admissible p → Admissible q → Admissible (fun n => p n + q n)
  | neg {p} : Admissible p → Admissible (fun n => -p n)
  | ideal {p q} : Admissible p → GP q → Admissible (fun n => p n * q n)
  | floor {k : ℕ} (θ : ℝ) (h : 0 < θ) (h' : θ < 1)
      (a : Fin k → ℝ) (p : Fin k → Time) :
      (∀ i, Admissible (p i)) → Admissible (fun n => ⌊θ + lin a p n⌋)

theorem Admissible.at_zero {p : Time} (hp : Admissible p) : p 0 = 0 := by
  induction hp with
  | zero | var => rfl
  | add _ _ ha hb => simp [ha, hb]
  | neg _ ha => simp [ha]
  | ideal _ _ ha => simp [ha]
  | floor θ h h' a p _ ih =>
    simp only [lin, ih, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨h.le, h'⟩

/-- Ties go down. -/
def rnd (x : ℝ) : ℤ := -⌊1/2 - x⌋

inductive Centered : (ℤ → ℝ) → Prop
  | zero : Centered (fun _ => 0)
  | var : Centered (fun n => n)
  | add {p q} : Centered p → Centered q → Centered (fun n => p n + q n)
  | mul {p q} : Centered p → Centered q → Centered (fun n => p n * q n)
  | scale (a : ℝ) {p} : Centered p → Centered (fun n => a * p n)
  | round {p} : Centered p → Centered (fun n => rnd (p n))

def IntegralCentered (p : Time) : Prop := Centered fun n => p n

end Witness
