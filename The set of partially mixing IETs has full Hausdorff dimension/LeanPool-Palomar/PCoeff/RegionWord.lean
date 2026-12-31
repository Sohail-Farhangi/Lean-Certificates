module

public import PCoeff.TraverseReturn
public import PCoeff.ShapeFlip

/-! # An itinerary far from both ends of a slowly translating interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Region
variable {D H B₀ Q : ℝ}


theorem vector_one (i : Fin k) : vector [i] = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [vector,visits,h,eq_comm]

theorem monotone_word (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hz : ∀ i, 0 < z i) (h : follows p x A a b)
    (h₁ : position p.top x i * z i + cost z A * |p.jump x i| ≤ a * z i)
    (h₂ : a * z i + cost z A * |p.jump x i| < (position p.top x i + x i) * z i) :
    vector A = (A.length:ℝ) • Pi.single i 1 := by
  induction A generalizing a with
  | nil => ext; simp [vector,visits]
  | cons j A ih =>
    rw [follows] at h
    have hn := mul_nonneg (cost_nn hz (j::A)) (abs_nonneg (p.jump x i))
    have ha : a ∈ piece p.top x i :=
      ⟨le_of_mul_le_mul_right ((le_add_of_nonneg_right hn).trans h₁) (hz i),
        lt_of_mul_lt_mul_right ((le_add_of_nonneg_right hn).trans_lt h₂) (hz i).le⟩
    obtain rfl := piece_unique hx ha h.1 (hp.2.2 i).1 (hp.2.2 j).1
    rw [cons_vector,vector_one,ih h.2,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_smul,one_smul,add_comm]
    all_goals
      rw [show i::A = [i]++A from rfl,cost_add,cost_one] at h₁ h₂
      rw [hp.iet_apply hx ha]
      have hl := mul_le_mul_of_nonneg_right (neg_le_abs (p.jump x i)) (hz i).le
      have hu := mul_le_mul_of_nonneg_right (le_abs_self (p.jump x i)) (hz i).le
      unfold Rows.jump at *
      linarith only [h₁,h₂,hl,hu]

end Region

end Traverse
end PMix.Fixed
