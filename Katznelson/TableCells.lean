module
public import Katznelson.RowsReal

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M P : ℕ} [NeZero M]

abbrev Key (n M P : ℕ) := Fin n × Fin M × Corner n (M^2) × Fin P
abbrev Paint (n M P : ℕ) := Ink (Key n M P)

def cell (z : Paint n M P) (i : Fin n) (l : Fin M) (q : Fin P) (a : Corner n (M^2)) :=
  entry z (i,l,a,q)

def value (z : Paint n M P) (i : Fin n) (d : Shift n) (q : Fin P)
    (l : Fin M) (x : Row n) :=
  phase (x.2 i) * mix (cell z i l q) i (offset d x.1)

def F (z : Paint n M P) (i : Fin n) (x : V n M) (d : Shift n) (q : Fin P) :=
  ∑ l, value z i d q l (x l)

variable (z : Paint n M P) (i : Fin n) (d : Shift n) (q : Fin P) (l : Fin M)

theorem bound (x : Row n) : ‖value z i d q l x‖ ≤ 4 := by
  rw [value,norm_mul,phase_unit,one_mul]
  exact mix_bound _ (fun _ => entry_bound ..) _ _

theorem close_value {x y : Row n} {δ : ℝ} (hδ : 0 ≤ δ) (h : near (M^2) x y δ) :
    ‖value z i d q l x - value z i d q l y‖ ≤ cost n * δ :=
  rotated_close _ (fun _ => entry_bound ..) _ hδ (fun j => (h j).1.add (d j)) (h i).2

theorem close_sum {x y : V n M} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ l, near (M^2) (x l) (y l) δ) :
    ‖F z i x d q - F z i y d q‖ ≤ M * (cost n * δ) := by
  rw [F,F,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum fun l _ => close_value z i d q l hδ (h l)).trans
    (by simp)

theorem push_value {s : Rates n} (b : Shift n) (x : Row n) :
    value z i d q l (change s b x) = phase (advance s b i) * value z i (b+d) q l x := by
  have he : offset d (offset b x.1) = offset (b+d) x.1 := by
    funext j
    simp [offset,add_assoc]
  simp only [value,change,he,phase_add]
  ring

theorem move_sum {s : Rates n} {b : Shift n} {x y : V n M} (h : Move s x y b) :
    ‖F z i y d q - phase (advance s b i) * F z i x (b+d) q‖ ≤ 8 + cost n := by
  obtain ⟨_,r,hr⟩ := h
  let δ := 1 / (M:ℝ)^4
  have hc := cost_pos n
  have hd : 0 ≤ δ := by unfold δ; positivity
  rw [F,F,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ l : Fin M, ((if r = l then 8 else 0) + cost n * δ))
  · apply sum_le_sum
    intro j _
    rw [← push_value]
    by_cases he : r = j
    · rw [ite_eq_left he]
      exact (norm_sub_le _ _).trans ((add_le_add (bound ..) (bound ..)).trans
        (by linarith [mul_nonneg hc.le hd]))
    rw [ite_eq_right he,zero_add]
    exact close_value _ _ _ _ _ hd (hr j (Ne.symm he))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have hm : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  rw [mul_left_comm]
  exact add_le_add le_rfl (mul_le_of_le_one_right hc.le (by
    unfold δ
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (le_self_pow₀ hm (by decide))))

end Katznelson.FiniteRotation.Table
end
