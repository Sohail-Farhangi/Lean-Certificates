module
public import Katznelson.BandMean

/-! Elementary averages, with no implicit sampling or integration on an infinite product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {f g : X → ℝ} {r a : ℝ}

def E (f : X → ℝ) := (∑ i, f i) / Fintype.card X

theorem congr (h : ∀ i, f i = g i) : E f = E g := by rw [funext h]

theorem E_const [Nonempty X] (r : ℝ) : E (fun _ : X => r) = r := by
  simp only [E,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem E_move (e : X ≃ Y) (g : Y → ℝ) : E (fun i => g (e i)) = E g := by
  rw [E,E,Equiv.sum_comp e g,Fintype.card_congr e]

theorem E_prod (f : X × Y → ℝ) :
    E f = E (fun i => E (fun j => f (i,j))) := by
  unfold E
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem E_swap (f : X → Y → ℝ) :
    E (fun i => E (f i)) = E (fun j => E (fun i => f i j)) := by
  unfold E
  rw [← sum_div,← sum_div,sum_comm]
  ring

theorem E_add (f g : X → ℝ) : E (fun i => f i + g i) = E f + E g := by
  simp only [E,sum_add_distrib,add_div]

theorem E_sub (f g : X → ℝ) : E (fun i => f i - g i) = E f - E g := by
  simp only [E,sum_sub_distrib,sub_div]

theorem E_mul (a : ℝ) (f : X → ℝ) : E (fun i => a * f i) = a * E f := by
  simp only [E,← mul_sum,mul_div_assoc]

theorem E_sum (g : Y → X → ℝ) : E (fun i => ∑ j, g j i) = ∑ j, E (g j) := by
  unfold E
  rw [sum_comm,sum_div]

theorem E_mono (h : ∀ i, f i ≤ g i) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem E_abs (f : X → ℝ) : |E f| ≤ E (fun i => |f i|) := by
  rw [E,E,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem E_bound [Nonempty X] (h : ∀ i, |f i| ≤ r) : |E f| ≤ r :=
  (E_abs f).trans ((E_mono h).trans_eq (E_const _))

end Katznelson.Lists
end
