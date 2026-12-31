module

public import PMix.Regular

/-! # Visits in the original, unshifted height coordinates -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Topology Finset Real
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

def away (η : ℝ) (x : Row k) := ∀ z, Grid z → η < ‖z - x‖

def hits (H : ℕ → Row k) (η t : ℝ) (b n : ℕ) :=
  (range n).filter fun j ↦ away η (t • H (b+j))

theorem hits_eq (A : ι → Square k) (h : Row k) (ω : ℕ → ι) (η t : ℝ) (b n : ℕ) :
    hits (height A h ω) η t b n =
      visits A η (height A h ω b) t (segment ω b n) n := by
  ext j
  simp only [hits,visits,mem_filter,mem_range]
  refine and_congr_right fun hj ↦ ?_
  have he : (segment ω b n).take j = segment ω b j := by
    conv_lhs => rw [← Nat.add_sub_of_le hj.le,segment_add]
    simp
  rw [height_add,he]
  simp only [away,close,not_exists,not_and,not_le]

theorem Regular.bands (r : Regular D δ h ω) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, ∀ t ∈ band D.B (height A h ω b),
      D.a*n < ((hits (height A h ω) D.η t b n).card:ℝ) := by
  filter_upwards [r.good] with n hn
  intro b t ht
  rw [hits_eq]
  exact lt_of_not_ge fun he ↦ hn b (.inr (.inl ⟨t,ht,he⟩))

theorem Regular.initial (r : Regular D δ h ω) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ initialBand D.a n,
      D.a*n < ((hits (height A h ω) D.η t 0 n).card:ℝ) := by
  filter_upwards [r.good] with n hn
  intro t ht
  rw [hits_eq]
  have he : height A h ω 0 = h := by simp [height,word,multiply]
  rw [he]
  exact lt_of_not_ge fun he ↦ hn 0 (.inl ⟨rfl,t,ht,he⟩)


theorem hits_shift (H : ℕ → Row k) (η t : ℝ) {u b n d : ℕ}
    (hl : b ≤ u + d) (hr : u ≤ b + d) :
    (hits H η t u (n-d)).card ≤ (hits H η t b n).card + d := by
  let S := hits H η t u (n-d)
  have he : (S \ range d).card ≤ (hits H η t b n).card := by
    apply card_le_card_of_injOn (fun i ↦ u+i-b)
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      rw [mem_range] at hi hj
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp; omega),?_⟩
      rw [show b + (u+i-b) = u+i by omega]
      exact ht
    · intro i hi j hj eq
      have hi' := (mem_sdiff.mp hi).2
      have hj' := (mem_sdiff.mp hj).2
      rw [mem_range] at hi' hj'
      dsimp at eq
      omega
  have hb : (S ∩ range d).card ≤ d :=
    (card_le_card inter_subset_right).trans_eq (card_range d)
  exact (card_sdiff_add_card_inter S (range d)).symm.le.trans (Nat.add_le_add he hb)

end PMix.Window
