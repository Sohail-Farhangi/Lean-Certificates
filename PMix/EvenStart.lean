module

public import PMix.ReversalPaths
public import PMix.RauzyTower
public import PMix.Orders

/-! # The initial order for the even case (§12) -/
@[expose] public section
noncomputable section
open PMix.Rauzy Finset
namespace PMix.Reversal

variable {n : ℕ}

def second (n : ℕ) : Fin (n+2) := ⟨1,by omega⟩

def evenRows (n : ℕ) := rotated (second n)

theorem even_valid (n : ℕ) : (evenRows n).Valid :=
  (walk_topStart (second n)).valid (reversal_valid _)

private theorem even_lt {i j : Fin (n+2)}
    (hi : second n ≤ i) (hj : j < Fin.last (n+1)) (hij : i < j) :
    evenOrder n j < evenOrder n i := by
  rw [Fin.lt_def,evenOrder_val,evenOrder_val]
  simp only [second,Fin.le_def,Fin.lt_def,Fin.val_last] at hi hj hij
  split_ifs <;> omega

private theorem after_pair {l : List (Fin (n+2))} (hs : l.Pairwise (· < ·))
    (hm : ∀ i ∈ l, second n ≤ i ∧ i < Fin.last (n+1)) :
    l.Pairwise (fun i j ↦ evenOrder n j < evenOrder n i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    exact List.pairwise_cons.mpr ⟨fun j hj ↦ even_lt (hm i List.mem_cons_self).1
      (hm j (List.mem_cons_of_mem _ hj)).2 (h₁ j hj),
      ih h₂ (fun j hj ↦ hm j (List.mem_cons_of_mem _ hj))⟩

theorem before_second (n : ℕ) : before (second n) = [0] := by
  have h : Iio (second n) = ({0} : Finset (Fin (n+2))) := by
    ext i
    rw [mem_Iio,mem_singleton,Fin.lt_def,Fin.ext_iff]
    simp only [second,Fin.val_zero]
    omega
  simp [before,h]

theorem rank_even (n : ℕ) :
    (evenRows n).bottom.Pairwise (fun i j ↦ evenOrder n i < evenOrder n j) := by
  simp only [evenRows,rotated,before_second,List.reverse_singleton,List.singleton_append]
  have h (i : Fin (n+2)) (hi : i ∈ (after (second n)).reverse) :
      second n ≤ i ∧ i < Fin.last (n+1) := by simpa [after] using hi
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
  · intro i hi
    have he : (evenOrder n (Fin.last (n+1))).val = 0 := by simp [evenOrder_val]
    rw [Fin.lt_def,he,evenOrder_val]
    rcases List.mem_cons.mp hi with rfl|hi
    · simp
    obtain ⟨h1,h2⟩ := h i hi
    change 1 ≤ i.val at h1
    change i.val < n+1 at h2
    rw [ite_eq_right (show i.val ≠ 0 by omega),ite_eq_right h2.ne]
    omega
  · intro i hi
    have hh := h i hi
    simp only [second,Fin.le_def,Fin.lt_def,Fin.val_last] at hh
    rw [Fin.lt_def,evenOrder_val,evenOrder_val,Fin.val_zero]
    split_ifs <;> omega
  · apply List.pairwise_reverse.mpr
    apply after_pair (List.sortedLT_iff_pairwise.mp (Ico _ _).sortedLT_sort)
    exact fun i hi ↦ h i (List.mem_reverse.mpr hi)

theorem even_iet (n : ℕ) (x : Fin (n+2) → ℝ) :
    (evenRows n).iet x = exchange (evenOrder n) x :=
  (even_valid n).iet_eq_exchange _ x
    (List.sortedLT_iff_pairwise.mp univ.sortedLT_sort) (rank_even n)

theorem even_to_reversal (n : ℕ) :
    Walk (evenRows n) (arrows .top (Fin.last (n+1)) (after (second n))) (reversal (n+1)) :=
  walk_topEnd _

end PMix.Reversal
