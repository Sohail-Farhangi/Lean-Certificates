module

public import PMix.AllWindows
public import PMix.Suffix

/-! # Difference phases and deterministic frequency counts -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower Finset Filter
open scoped Classical
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η x y t : ℝ} {s m : ℕ}

def fault (H : ℕ → Row k) (η t : ℝ) (i : ℕ) := away η (t • H i)

theorem fault_diff {i : ℕ} (h : fault H η (x-y) i) :
    fault H (η/2) x i ∨ fault H (η/2) y i := by
  by_contra! he
  simp only [fault,away,not_forall,not_lt] at he
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := he
  have hh := h (u-v) (hu.sub hv)
  rw [sub_smul,sub_sub_sub_comm] at hh
  linarith only [hu',hv',hh,norm_sub_le (u-x • H i) (v-y • H i)]

theorem fault_abs {i : ℕ} (hp : 0 ≤ η) (h : fault H η |t| i) :
    fault H (η/2) t i := by
  intro z hz
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h
    exact (half_le_self hp).trans_lt (h z hz)
  rw [abs_of_nonpos ht] at h
  have hh := h (0-z) ((grid_zero k).sub hz)
  rw [zero_sub,neg_smul,neg_sub_neg,norm_sub_rev] at hh
  exact (half_le_self hp).trans_lt hh

theorem from_hits {t' η' : ℝ} (h : ∀ i, fault H η t i → fault H η' t' i)
    (hle : s ≤ m) :
    ((hits H η t s (m-s)).card : ℝ) ≤ weight (fault H η' t') s m := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i ↦ s+i)
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _, by dsimp; omega⟩,h (s+i) hf⟩
  intro i _ j _ hij
  exact Nat.add_left_cancel hij

theorem sub_weight (H : ℕ → Row k) (η x y : ℝ) (s m : ℕ) :
    weight (fault H η (x-y)) s m ≤
      weight (fault H (η/2) x) s m + weight (fault H (η/2) y) s m :=
  weight_dom fun _ ↦ fault_diff

end PMix.Cascade
