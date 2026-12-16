module
public import Katznelson.Frames

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s)
  {x y : H.Frame} {a : Move n}

theorem dom {x : H.Frame} (b : Bool) (l : Fin M) :
    ‖((x.w b l : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (x.bounds b l).1]
  exact (x.bounds b l).2

theorem osc_main (z : H.Seed P) (i j : Fin n) (h : H.Main x y j) (d d' : Fin n → ℤ)
    (he : ∀ t : Fin n, t.val ≤ i.val → d' t = d t + lead (some j) t)
    (q : Fin P × Bool) :
    ‖H.osc z i y d' q - ch (later (some j) i.val) (root s) * H.osc z i x d q‖ ≤ 16 := by
  obtain ⟨hv,hw⟩ := h q.2
  simp only [osc,signal,hv,hw]
  rw [mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => 1/(M:ℝ) * 4) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    rcases Nat.eq_zero_or_pos M with ht | ht
    · rw [ht]; norm_num
    rw [mul_one_div,div_self (by positivity)]
    norm_num
  rw [mul_left_comm (ch ..),← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (H.dom ..)).trans
  rw [colour,colour,H.translate i j _ d d' he l,← mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul (H.phase i j _ l) (entry_bound _ _) (norm_nonneg _) (by positivity)

theorem osc_side (z : H.Seed P) (i : Fin n) (h : H.Side x y) (d : Fin n → ℤ)
    (q : Fin P × Bool) :
    ‖H.osc z i y d q - H.osc z i x d q‖ ≤ 16 := by
  obtain ⟨r,hr⟩ := h
  have hp : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := r.isLt; omega)
  simp only [osc,signal,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun l => 1/(M:ℝ) * 8 + if l = r then 8 else 0)
    (fun l _ => ?_)).trans
  · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_one_div,div_self (by linarith)]
    simp
    norm_num
  by_cases hl : l = r
  · simp only [hl,↓reduceIte]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul (H.dom ..) (H.colour_le ..) (norm_nonneg _) (by norm_num))
      (mul_le_mul (H.dom ..) (H.colour_le ..) (norm_nonneg _) (by norm_num))).trans
    linarith [one_div_nonneg.mpr (show (0:ℝ) ≤ M by positivity)]
  simp only [hl,↓reduceIte,add_zero]
  have hc := (hr q.2 l hl).symm.mono (show grain M ≤ 1/M from
    div_le_self (by positivity) hp)
  apply hc.scaled (y.bounds q.2 l).1 (x.bounds q.2 l).1 _ _
    (H.colour_le ..) (H.colour_le ..)
  intro he
  obtain ⟨he₁,he₂⟩ := H.stable i _ _ d l he
  rw [colour,colour,he₁,he₂]

theorem osc_step (z : H.Seed P) (h : H.Transit x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P × Bool) :
    ‖H.osc z i y d' q - ch (later a i.val) (root s) * H.osc z i x d q‖ ≤ 16 := by
  cases a with
  | some j => exact H.osc_main z i j h d d' (fun t _ => he t) q
  | none =>
    have hd : d' = d := funext fun j => by simpa [lead] using he j
    rw [hd,later,ch_0,one_mul]
    exact H.osc_side z i h d q

end Katznelson.FiniteRotation.Rows
end
