module

public import PMix.Rauzy
public import PMix.PositiveLoop

/-!
# Verification of the reversal loops as labelled Rauzy paths (§4.1)

The top and bottom rows here are lists of labels, not ranks. First the
initial top run rotates the bottom suffix, leaving i at the right end.
A complete bottom tour then restores the top order, and the remaining top
moves restore reversal. The products associated to the resulting walks
are exactly the matrices of LoopProducts.lean.
-/

@[expose] public section
noncomputable section

open Finset PMix.Rauzy

namespace PMix.Reversal

variable {n : ℕ}

private theorem sort_union {α : Type*} [LinearOrder α] (A B : Finset α)
    (h : ∀ i ∈ A, ∀ j ∈ B, i < j) : (A ∪ B).sort = A.sort ++ B.sort := by
  have hs : (A.sort ++ B.sort).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨List.sortedLT_iff_pairwise.mp A.sortedLT_sort,
      List.sortedLT_iff_pairwise.mp B.sortedLT_sort, ?_⟩
    simpa only [mem_sort] using h
  have he := (List.toFinset_sort (· ≤ ·) hs.nodup).mpr
    (hs.imp (fun hij ↦ le_of_lt hij))
  simpa only [List.toFinset_append, sort_toFinset] using he

private theorem sort_desc_reverse {α : Type*} [LinearOrder α] (A : Finset α) :
    (A.sort (· ≥ ·)).reverse = A.sort := by
  have hs : (A.sort (· ≥ ·)).reverse.Pairwise (· ≤ ·) :=
    List.pairwise_reverse.mpr (A.pairwise_sort (· ≥ ·))
  have he := (List.toFinset_sort (· ≤ ·) (List.nodup_reverse.mpr (A.sort_nodup _))).mpr hs
  simpa only [List.toFinset_reverse, sort_toFinset] using he.symm

def before (i : Fin (n+1)) : List (Fin (n+1)) := (Iio i).sort
def after (i : Fin (n+1)) : List (Fin (n+1)) := (Ico i (Fin.last n)).sort
def descending (i : Fin (n+1)) : List (Fin (n+1)) := (Ioi i).sort (· ≥ ·)

def increasing (n : ℕ) : List (Fin (n+1)) := (univ : Finset (Fin (n+1))).sort

def reversal (n : ℕ) : Rows (Fin (n+1)) := ⟨increasing n, (increasing n).reverse⟩

theorem reversal_valid (n : ℕ) : (reversal n).Valid := by
  simp [Rows.Valid, reversal, increasing]

theorem increasing_at (i : Fin (n+1)) :
    increasing n = before i ++ i :: (descending i).reverse := by
  have hu : (univ : Finset (Fin (n+1))) = Iio i ∪ insert i (Ioi i) := by
    ext j
    simp only [mem_univ, mem_union, mem_Iio, mem_insert, mem_Ioi, true_iff]
    exact lt_trichotomy j i
  have h (x) (hx : x ∈ Iio i) (y) (hy : y ∈ insert i (Ioi i)) : x < y := by
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_Iio.mp hx
    · exact (mem_Iio.mp hx).trans (mem_Ioi.mp hy)
  unfold increasing before descending
  rw [hu, sort_union _ _ h, sort_insert _ (fun _ hj ↦ (mem_Ioi.mp hj).le) (by simp),
    sort_desc_reverse]

theorem increasing_last (n : ℕ) :
    increasing n = before (Fin.last n) ++ [Fin.last n] := by
  have ht : Ioi (Fin.last n) = ∅ :=
    eq_empty_of_forall_notMem fun j hj ↦ (Fin.le_last j).not_gt (mem_Ioi.mp hj)
  rw [increasing_at (Fin.last n)]
  simp [descending, ht]

theorem split_losers (i : Fin (n+1)) : before (Fin.last n) = before i ++ after i := by
  have hu : Iio (Fin.last n) = Iio i ∪ Ico i (Fin.last n) := by
    ext j
    simp only [mem_union, mem_Iio, mem_Ico]
    exact ⟨fun h ↦ (lt_or_ge j i).imp_right fun hi ↦ ⟨hi,h⟩,
      fun h ↦ h.elim (fun h' ↦ h'.trans_le (Fin.le_last i)) And.right⟩
  unfold before after
  rw [hu, sort_union _ _ (fun _ hh _ hk ↦ (mem_Iio.mp hh).trans_le (mem_Ico.mp hk).1)]

theorem after_cons {i : Fin (n+1)} (hi : i < Fin.last n) :
    after i = i :: (Ioo i (Fin.last n)).sort := by
  have hu : Ico i (Fin.last n) = insert i (Ioo i (Fin.last n)) := by
    ext j
    simp only [mem_Ico, mem_insert, mem_Ioo]
    constructor
    · rintro ⟨h,h'⟩
      exact (eq_or_lt_of_le h).imp Eq.symm fun hh ↦ ⟨hh,h'⟩
    · rintro (rfl|⟨h,h'⟩)
      · exact ⟨le_rfl,hi⟩
      · exact ⟨h.le,h'⟩
  unfold after
  rw [hu, sort_insert _ (fun _ hj ↦ (mem_Ioo.mp hj).1.le) (by simp)]

/-- The state at the break between the two top runs. -/
def rotated (i : Fin (n+1)) : Rows (Fin (n+1)) :=
  ⟨increasing n, Fin.last n :: ((before i).reverse ++ (after i).reverse)⟩

theorem rotated_last {i : Fin (n+1)} (hi : i < Fin.last n) :
    (rotated i).bottom =
      (Fin.last n :: ((before i).reverse ++ (Ioo i (Fin.last n)).sort.reverse)) ++ [i] := by
  simp [rotated, after_cons hi]

private theorem not_before (i : Fin (n+1)) : Fin.last n ∉ before i := by
  rw [before, mem_sort, mem_Iio]
  exact (Fin.le_last i).not_gt

private theorem not_after (i : Fin (n+1)) : Fin.last n ∉ after i := by simp [after]

theorem walk_topStart (i : Fin (n+1)) :
    Walk (reversal n) (arrows .top (Fin.last n) (before i)) (rotated i) := by
  have h := walk_run .top (Fin.last n) (before (Fin.last n)) [] (after i).reverse
    (before i) (by simp) (by simpa using not_after i) (not_before i)
  have he : (increasing n).reverse = Fin.last n :: ((after i).reverse ++ (before i).reverse) := by
    rw [increasing_last, split_losers i]
    simp
  simpa only [orient, List.nil_append, ← increasing_last, ← he, reversal, rotated] using h

theorem walk_bottomSweep {i : Fin (n+1)} (hi : i < Fin.last n) :
    Walk (rotated i) (arrows .bottom i (descending i)) (rotated i) := by
  let a := Fin.last n :: ((before i).reverse ++ (Ioo i (Fin.last n)).sort.reverse)
  have h := walk_run .bottom i a (before i) [] (descending i) (by simp [before])
    (by simp) (by simp [descending])
  have he : a ++ [i] = (rotated i).bottom := (rotated_last hi).symm
  simpa only [orient, List.nil_append, List.append_nil, he, ← increasing_at, rotated] using h

theorem walk_topEnd (i : Fin (n+1)) :
    Walk (rotated i) (arrows .top (Fin.last n) (after i)) (reversal n) := by
  have h := walk_run .top (Fin.last n) (before (Fin.last n)) [] (before i).reverse
    (after i) (by simp) (by simpa using not_before i) (not_after i)
  have he : (increasing n).reverse = Fin.last n :: ((after i).reverse ++ (before i).reverse) := by
    rw [increasing_last, split_losers i]
    simp
  simpa only [orient, List.nil_append, ← increasing_last, ← he, reversal, rotated] using h

def topWord (n : ℕ) := arrows .top (Fin.last n) (before (Fin.last n))

def detourWord (i : Fin (n+1)) :=
  arrows .top (Fin.last n) (before i) ++ arrows .bottom i (descending i) ++
    arrows .top (Fin.last n) (after i)

theorem walk_topLoop (n : ℕ) : Walk (reversal n) (topWord n) (reversal n) := by
  have h := walk_run .top (Fin.last n) (before (Fin.last n)) [] []
    (before (Fin.last n)) (by simp) (by simp) (not_before _)
  simpa [reversal, topWord, increasing_last, orient] using h

theorem walk_detour {i : Fin (n+1)} (hi : i < Fin.last n) :
    Walk (reversal n) (detourWord i) (reversal n) :=
  ((walk_topStart i).append (walk_bottomSweep hi)).append (walk_topEnd i)

theorem topWord_sides (n : ℕ) :
    (topWord n).map Arrow.side = List.replicate n .top := by
  simp only [topWord, arrows_sides, before, length_sort, Fin.card_Iio, Fin.val_last]

theorem detourWord_sides (i : Fin (n+1)) :
    (detourWord i).map Arrow.side =
      List.replicate i.val .top ++ List.replicate (n-i.val) .bottom ++
      List.replicate (n-i.val) .top := by
  simp only [detourWord, List.map_append, arrows_sides, before, after, descending,
    length_sort, Fin.card_Iio, Fin.card_Ioi, Fin.card_Ico, Fin.val_last, Nat.add_sub_cancel]

variable (R : Type*) [CommRing R]

theorem product_arrows (s : Side) (w : Fin (n+1)) (l : List (Fin (n+1))) :
    product R (arrows s w l) = run R w l := by
  simp only [product, arrows, List.map_map, Function.comp_def, Arrow.matrix, run]

theorem product_topWord (n : ℕ) : product R (topWord n) = topLoop R n := by
  rw [topWord, product_arrows]
  rfl

theorem product_detourWord (i : Fin (n+1)) : product R (detourWord i) = detour R i := by
  rw [detourWord, product_append, product_append, product_arrows, product_arrows, product_arrows]
  rfl

/-- Concatenating complete detours yields a closed walk. -/
theorem walk_detours (l : List (Fin (n+1))) (hl : ∀ i ∈ l, i < Fin.last n) :
    Walk (reversal n) (l.flatMap detourWord) (reversal n) := by
  induction l with
  | nil => exact .nil _
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact (walk_detour (hl i List.mem_cons_self)).append
      (ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))

theorem product_detours (l : List (Fin (n+1))) :
    product R (l.flatMap detourWord) = (l.map (detour R)).prod := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    rw [List.flatMap_cons, product_append, product_detourWord, ih, List.map_cons, List.prod_cons]

def positiveWord (n : ℕ) :=
  (before (Fin.last n)).flatMap detourWord ++ topWord n

theorem walk_positiveLoop (n : ℕ) :
    Walk (reversal n) (positiveWord n) (reversal n) :=
  (walk_detours _ (fun i hi ↦ by simpa only [before, mem_sort, mem_Iio] using hi)).append
    (walk_topLoop n)

theorem product_positiveWord (n : ℕ) : product R (positiveWord n) = positiveLoop R n := by
  rw [positiveWord, product_append, product_detours, product_topWord]
  rfl

end PMix.Reversal
