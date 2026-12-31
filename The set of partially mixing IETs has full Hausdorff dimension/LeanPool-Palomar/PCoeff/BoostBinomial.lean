module

public import PCoeff.BoostRare

/-! # A binomial moment for the number of long symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

open Real
def count : List (ι ⊕ η) → ℕ
  | [] => 0
  | .inl _ :: w => count w
  | .inr _ :: w => count w + 1

theorem binomial (n j : ℕ) :
    (mix P Q hp hl).iid.ev j n (fun w ↦ exp (-(count w : ℝ))) =
      (1-ρ+ρ*exp (-1)) ^ n := by
  induction n generalizing j with
  | zero =>
    change exp (-(count ([] : List (ι ⊕ η)) : ℝ)) = _
    simp [count]
  | succ n ih =>
    rw [Trials.ev]
    rw [show (mix P Q hp hl).iid.prob j = (mix P Q hp hl).free from rfl]
    rw [split]
    have he (i : η) (w : List (ι ⊕ η)) :
        exp (-(count (.inr i :: w) : ℝ)) = exp (-1) * exp (-(count w : ℝ)) := by
      rw [count,Nat.cast_add,Nat.cast_one,neg_add,exp_add,mul_comm]
    simp only [he]
    simp only [count,Trials.scale,ih,← sum_mul,P.total,Q.total]
    rw [pow_succ]
    ring

end PMix.Fixed.Boost
