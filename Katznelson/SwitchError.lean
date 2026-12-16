module
public import Katznelson.SwitchPenalty

/-! Exact accounting for a later phase register and the total horizontal cost of all preceding potentials. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

theorem delta_dist {α β : Torus} {z : ℝ} (hz : α-β = (z:Torus)) :
    dist (rot α) (rot β) ≤ 2*π*|z| := by
  have he : α = (z:Torus)+β := sub_eq_iff_eq_add.mp hz
  rw [he,rot_add]
  have hh := spin_right (rot (z:Torus)) 1 (rot β)
  rw [one_mul] at hh
  rw [hh,← rot_zero,spin_dist]
  simpa using chord z 0

theorem later [∀ l, NeZero (q l)] (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : b < j) {ε : ℝ}
    (hh : |h b j x (v.1 b+(a b i).1) - h b j x (v.1 b) - amount ((a b i).2 j)| ≤ ε) :
    dist (rot (phase h x (v + hop k a b i) j)) (rot (phase h x v j)) ≤ 2*π*ε := by
  let z := amount ((a b i).2 j) - (h b j x (v.1 b+(a b i).1) - h b j x (v.1 b))
  have hz : |z| ≤ ε := by unfold z; rwa [abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*π))
  apply delta_dist
  rw [phase,phase,late_reg k a v i hj,turn_add]
  unfold z
  rw [← penalty_add h x v k a i hj,AddCircle.coe_sub,amount_turn,AddCircle.coe_sub]
  abel

theorem across (h : Charges X p) (x x' : X) (v : Masks p q) (j : Fin B) {ε : ℝ}
    (he : 0 ≤ ε) (hh : ∀ b, |h b j x' (v.1 b) - h b j x (v.1 b)| ≤ ε) :
    dist (rot (phase h x' v j)) (rot (phase h x v j)) ≤ 2*π*(B*ε) := by
  have hg : |penalty h x v.1 j - penalty h x' v.1 j| ≤ B*ε := by
    rw [abs_sub_comm,penalty,penalty,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=Iio j) (fun i _ => hh i)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (card_le_univ (Iio j)).trans (Fintype.card_fin B).le) he
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*π))
  apply delta_dist
  rw [phase,phase,AddCircle.coe_sub]
  abel

end Katznelson.Switches
end
