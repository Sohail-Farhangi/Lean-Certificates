module

public import PMix.Frame
public import PMix.TrialsSplit

/-! # The blocks touching prescribed positions -/
@[expose] public section
noncomputable section
open PMix.Tree Finset
open scoped Classical
namespace PMix.Window

def imposed (f : ℕ → Prop) (b n : ℕ) : Finset ℕ :=
  (range n).filter fun j ↦ f (b+j)

def chargedBlocks (f : ℕ → Prop) (b m N : ℕ) :=
  insert 0 (insert (N-1) ((imposed f b (m*N)).image fun j ↦ j/m))

variable {f : ℕ → Prop} {b m N i : ℕ}

theorem chargedBlocks_card (f : ℕ → Prop) (b m N : ℕ) :
    (chargedBlocks f b m N).card ≤ (imposed f b (m*N)).card + 2 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) _

theorem untouched (hm : 0 < m) (hi : i+1 ≤ N) (h : i ∉ chargedBlocks f b m N) :
    0 < i ∧ i+1 < N ∧ ∀ j, b + m*i ≤ j → j < b + m*i + m → ¬ f j := by
  simp only [chargedBlocks,mem_insert,not_or] at h
  refine ⟨by omega,by omega,?_⟩
  intro j hj ht hfj
  apply h.2.2
  have he := Nat.mul_le_mul_left m hi
  rw [Nat.mul_succ] at he
  refine mem_image.mpr ⟨j-b,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le (by omega : b ≤ j)]⟩,?_⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hm,Nat.mul_comm,Nat.mul_succ]; omega
  · rw [Nat.le_div_iff_mul_le hm,Nat.mul_comm];omega

theorem ev_untouched {ι : Type*} [Fintype ι] (P : Dictionary ι)
    (hm : 0 < m) (hi : i+1 ≤ N) (hf : i ∉ chargedBlocks f b m N) (g : List ι → ℝ) :
    (P.trials f).ev (b+m*i) m g = P.iid.ev (b+m*i) m g := by
  apply Trials.agree
  intro j hj ht
  funext a
  change P.step f j a = P.free a
  rw [Dictionary.step,ite_eq_right ((untouched hm hi hf).2.2 j hj ht)]

end PMix.Window
