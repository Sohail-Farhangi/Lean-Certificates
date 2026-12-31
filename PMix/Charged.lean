module

public import PMix.Patterns
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-! # Costs across gaps of arbitrary length (§5)
The weight is only tracked at retained checkpoints. A long gap is paid
for by marking both edges adjacent to every deleted checkpoint. The
endpoints may be artificial if their adjoining edges are charged as well.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace PMix.Window

def charged (J F : Finset ℕ) := J ∪ J.image Nat.pred ∪ F

theorem charged_card (J F : Finset ℕ) : (charged J F).card ≤ 2 * J.card + F.card := by
  unfold charged
  have h₁ := card_union_le (J ∪ J.image Nat.pred) F
  have h₂ := card_union_le J (J.image Nat.pred)
  have h₃ : (J.image Nat.pred).card ≤ J.card := card_image_le
  omega

def paid (E : Finset ℕ) (j : ℕ) : ℕ := (E ∩ range j).card

theorem paid_step (E : Finset ℕ) (j : ℕ) :
    paid E (j+1) = paid E j + if j ∈ E then 1 else 0 := by
  by_cases h : j ∈ E <;> simp [paid,range_add_one,inter_insert_of_mem,
    inter_insert_of_notMem,h]

theorem paid_mono (E : Finset ℕ) : Monotone (paid E) :=
  monotone_nat_of_le_succ fun j ↦ by rw [paid_step]; omega

variable {J F : Finset ℕ} {i j N : ℕ}

theorem paid_range {E : Finset ℕ} (hij : i ≤ j) (he : ∀ m, i ≤ m → m < j → m ∈ E) :
    paid E j = paid E i + (j-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [paid_step,ite_eq_left (he j h (by omega)),ih (fun m hm hm' ↦ he m hm (by omega))]
    omega

theorem paid_gap (hij : i < j) (hg : ∀ m, i < m → m < j → m ∈ J)
    (hex : j ≠ i+1 ∨ i ∈ F) : paid (charged J F) j = paid (charged J F) i + (j-i) := by
  apply paid_range hij.le
  intro m hm hm'
  by_cases hi : i = m
  · subst m
    rcases hex with h|h
    · have hm := hg (i+1) (by omega) (by omega)
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i+1,hm,rfl⟩))
    · exact mem_union_right _ h
  · exact mem_union_left _ (mem_union_left _ (hg m (by omega) hm'))

theorem previous (hz : 0 ∉ J) (hj : 0 < j) :
    ∃ i < j, i ∉ J ∧ ∀ m, i < m → m < j → m ∈ J := by
  let E := range j \ J
  have he : E.Nonempty := ⟨0,mem_sdiff.mpr ⟨mem_range.mpr hj,hz⟩⟩
  obtain ⟨hl,hn⟩ := mem_sdiff.mp (max'_mem E he)
  refine ⟨_,mem_range.mp hl,hn,fun m hm hm' ↦ ?_⟩
  by_contra h
  exact hm.not_ge (le_max' E _ (mem_sdiff.mpr ⟨mem_range.mpr hm',h⟩))

end PMix.Window
