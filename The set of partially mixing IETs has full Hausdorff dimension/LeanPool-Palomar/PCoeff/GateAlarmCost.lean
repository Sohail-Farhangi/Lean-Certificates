module

public import PCoeff.GateAlarm

/-! # Probability cost of an arbitrary finite list of normals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable [Fintype ι] {P : Dictionary ι} {L : ℕ} {γ : ℝ}


theorem alarm_cost (hd : d ≤ m) (V : Finset (Row k)) (j : ℕ)
    (hn : ∀ (b : ℕ) (v : Row k), v ≠ 0 → P.iid.ev b d (mixed A v) ≤ exp (-γ*d)) :
    P.iid.ev j m (fun w ↦ flagOf (alarm A V (w.drop (m-d)))) ≤ V.card * exp (-γ*d) := by
  rw [drop P.iid (fun w ↦ flagOf (alarm A V w)) hd]
  let b := j+(m-d)
  let U := V.erase 0
  calc
    _ ≤ P.iid.ev b d (fun w ↦ ∑ v ∈ U, mixed A v w) := by
      apply Trials.mono
      intro w _
      have hnn (v : Row k) (_ : v ∈ U) : 0 ≤ mixed A v w := by
        unfold mixed flagOf; split <;> norm_num
      unfold flagOf
      split
      · rename_i hf
        obtain ⟨v,hv,hu,hs⟩ := hf
        have hv' : v ∈ U := mem_erase.mpr ⟨hu,hv⟩
        exact le_trans (by simp [mixed,flagOf,hs]) (single_le_sum hnn hv')
      · exact sum_nonneg hnn
    _ = ∑ v ∈ U, P.iid.ev b d (mixed A v) := Trials.ev_sum ..
    _ ≤ ∑ _v ∈ U, exp (-γ*d) := sum_le_sum fun v hv ↦ hn b v (mem_erase.mp hv).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (erase_subset _ _))) (exp_pos _).le

end PMix.Window.Gate
