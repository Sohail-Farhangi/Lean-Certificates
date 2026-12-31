module

public import PMix.GapBill
public import PMix.GridBox
public import PMix.GapRatio

/-! # Summing a child's possible corrections, then summing over parents -/
@[expose] public section
noncomputable section
open Matrix Finset PMix.Wedge
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {h h' z : Row k} {θ B K a δ η : ℝ} {n : ℕ} {s : Finset (Row k)}

theorem bill_sum (ht : 0 ≤ θ) (hb : 1 ≤ B) (hk : 1 ≤ K) (hn : 0 < n)
    (ha : 0 < a) (hz : Grid z)
    (hs : ∀ v ∈ s, Grid v ∧ ‖v-z‖ ≤ K*B^n ∧ a ≤ K*B^n * altitude h v) :
    ∑ v ∈ s, cost θ h v ≤ a^(-θ) * Real.exp (bill k θ K B * n) := by
  let R := K * B^n
  have hr : 0 < R := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hb))
  have hsub : s ⊆ gridBox z R := by
    intro v hv
    obtain ⟨hu,hv',_⟩ := hs v hv
    exact mem_gridBox (hu.sub hz) hv'
  have hc := (Nat.cast_le.mpr (card_le_card hsub)).trans (gridBox_card z hr.le)
  calc
    _ ≤ ∑ _v ∈ s, (a^(-θ) * R^θ) :=
      sum_le_sum fun v hv ↦ inverse_transfer ht ha hr (hs v hv).2.2
    _ = a^(-θ) * ((s.card:ℝ)*R^θ) := by rw [sum_const,nsmul_eq_mul,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc
      (Real.rpow_nonneg hr.le _)).trans (bill_bound k ht hk hb hn)) (Real.rpow_nonneg ha.le _)

theorem family_bound {p : Finset (Row k)} (w : Row k → ℝ) (hw : ∀ v, 0 ≤ w v)
    (link : Row k → Row k → Prop) (f : Row k → ℝ)
    (hs : ∀ v ∈ s, ∃ u ∈ p, link u v)
    (hf : ∀ u ∈ p, ∑ v ∈ s.filter (link u), w v ≤ f u) :
    ∑ v ∈ s, w v ≤ ∑ u ∈ p, f u := by
  calc
    _ ≤ ∑ v ∈ s, ∑ u ∈ p, if link u v then w v else 0 := by
      apply sum_le_sum
      intro v hv
      obtain ⟨u,hu,he⟩ := hs v hv
      exact le_trans (le_of_eq (ite_eq_left he).symm)
        (single_le_sum (f := fun a ↦ if link a v then w v else 0)
          (fun _ _ ↦ by split <;> first | exact hw v | exact le_rfl) hu)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun u hu ↦ by rw [← sum_filter]; exact hf u hu

end PMix.Window
