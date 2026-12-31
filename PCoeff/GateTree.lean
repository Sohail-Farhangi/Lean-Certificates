module

public import PMix.GridBox
public import PMix.Charged
public import PMix.Stretch

/-! # The endpoint tree for a fixed set of charged edges -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


def choices (B : ℝ) (i : ℕ) (x : Row k) : Finset (Row k) :=
  if i ∈ J then gridBox (x ᵥ* F i) (1+B) else {x ᵥ* F i}

def paths (B R : ℝ) : ℕ → Finset (Row k)
  | 0 => gridBox 0 R
  | i+1 => (paths B R i).biUnion (choices F J B i)

theorem paths_bound (hb : 0 < B) (hr : 0 ≤ R) (n : ℕ) :
    ((paths F J B R n).card:ℝ) ≤ (2*R+1)^k * ((2*(1+B)+1)^k)^paid J n := by
  induction n with
  | zero => simpa [paths,paid] using gridBox_card (0 : Row k) hr
  | succ i ih =>
    rw [paid_step,pow_add,← mul_assoc,paths]
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    by_cases h : i ∈ J
    · rw [choices,ite_eq_left h,ite_eq_left h,pow_one]
      exact gridBox_card _ (by positivity)
    simp [choices,h]

end PMix.Window.Gate
