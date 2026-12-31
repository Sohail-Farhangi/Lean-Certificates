module

public import PCoeff.ThreadUnique

/-! # Sorting the samples on each individual label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


def samples (F' : α → Fin k) (Y : α → ℝ) (i : Fin k) : List α :=
  ((Finset.univ : Finset α).toList.filter (fun a ↦ decide (F' a = i))).mergeSort
    (fun a b ↦ decide (Y a ≤ Y b))

theorem samples_mem {a : α} : a ∈ samples F' Y i ↔ F' a = i := by
  unfold samples
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

theorem samples_once (F' : α → Fin k) (Y : α → ℝ) (i : Fin k) :
    (samples F' Y i).Nodup := by
  unfold samples
  exact (Finset.nodup_toList _).filter _ |>.perm (List.mergeSort_perm _ _).symm

theorem samples_order (F' : α → Fin k) (Y : α → ℝ) (i : Fin k) :
    (samples F' Y i).Pairwise (fun a b ↦ Y a ≤ Y b) := by
  have ht (a b c : α) (h : decide (Y a ≤ Y b) = true) (g : decide (Y b ≤ Y c) = true) :
      decide (Y a ≤ Y c) = true := decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g))
  have hf (a b : α) : (decide (Y a ≤ Y b) || decide (Y b ≤ Y a)) = true := by
    simpa using le_total (Y a) (Y b)
  unfold samples
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le:=fun a b ↦ decide (Y a ≤ Y b)) ht hf
    (Finset.univ.toList.filter (fun a ↦ decide (F' a = i)))

end Thread

end Hinge

end Prism
end PMix.Fixed
