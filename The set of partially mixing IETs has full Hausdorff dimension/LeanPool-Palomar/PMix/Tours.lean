module

public import PMix.ReversalPaths

/-! # Multiple tours of one winning letter -/
@[expose] public section
open Matrix Finset
namespace PMix.Rauzy

variable {α : Type*} {r : Rows α} {w : List (Arrow α)}

def copies (w : List (Arrow α)) : ℕ → List (Arrow α)
  | 0 => []
  | m+1 => copies w m ++ w

theorem Walk.copies (h : Walk r w r) (m : ℕ) : Walk r (PMix.Rauzy.copies w m) r := by
  induction m with
  | zero => exact .nil _
  | succ m ih => exact ih.append h

theorem copies_side {s : Side} {l : ℕ} (h : w.map Arrow.side = List.replicate l s) (m : ℕ) :
    (copies w m).map Arrow.side = List.replicate (m*l) s := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    rw [copies,List.map_append,ih,h,Nat.succ_mul,List.replicate_add]

variable [DecidableEq α] [Fintype α]

theorem product_copies (R : Type*) [CommRing R] (w : List (Arrow α)) (m : ℕ) :
    product R (copies w m) = (product R w)^m := by
  induction m with
  | zero => simp [copies,product]
  | succ m ih => rw [copies,product_append,ih,pow_succ]

end PMix.Rauzy

namespace PMix.Reversal
open PMix.Rauzy

variable {n : ℕ}
def bottomWord (n : ℕ) := arrows .bottom (0 : Fin (n+1)) (descending 0)

theorem before_zero (n : ℕ) : before (0 : Fin (n+1)) = [] := by
  unfold before
  rw [show Iio (0 : Fin (n+1)) = ∅ from
    eq_empty_of_forall_notMem fun i hi ↦ Fin.not_lt_zero i (mem_Iio.mp hi)]
  simp

theorem rotated_zero (n : ℕ) : rotated (0 : Fin (n+1)) = reversal n := by
  have hh := walk_topStart (0 : Fin (n+1))
  rw [before_zero] at hh
  exact (hh.unique (.nil _) rfl).2

theorem walk_bottom (hn : 0 < n) : Walk (reversal n) (bottomWord n) (reversal n) := by
  have h := walk_bottomSweep (i := (0 : Fin (n+1))) (show (0:ℕ) < n from hn)
  rw [rotated_zero] at h
  exact h

theorem bottom_sides (n : ℕ) :
    (bottomWord n).map Arrow.side = List.replicate n .bottom := by
  simp [bottomWord,arrows_sides,descending]

theorem bottom_matrix (R : Type*) [CommRing R] (n : ℕ) :
    product R (bottomWord n) = shear R 0 1 := by
  rw [bottomWord,product_arrows]
  change bottomSweep R (0 : Fin (n+1)) = _
  have h : Iio (0 : Fin (n+1)) = ∅ :=
    eq_empty_of_forall_notMem fun i hi ↦ Fin.not_lt_zero i (mem_Iio.mp hi)
  rw [bottomSweep_eq,shear,generator_blocks,h,block_empty,sub_zero,one_smul]

end PMix.Reversal
