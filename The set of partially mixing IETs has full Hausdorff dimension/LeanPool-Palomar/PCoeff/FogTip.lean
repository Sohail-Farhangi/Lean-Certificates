module

public import PCoeff.MistRival

/-! # Last coordinates and their predecessors -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


def Terminal (A : List (Fin k)) (i : Fin k) := ∃ U, A = U ++ [i]

theorem Terminal.next (ht : Terminal A i) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (hj : j ≠ i) : ∃ m, After A j m := by
  obtain ⟨U,rfl⟩ := ht
  exact next_pos hn (hf j) hj

theorem Terminal.total (ht : Terminal A i) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (z : Fin k → ℝ) :
    position A z i + z i = ∑ m, z m := by
  obtain ⟨U,rfl⟩ := ht
  rw [← spanLen_full hn hf z,suffix_position hn,spanLen_append]
  simp [spanLen]

end Strand

end Hinge

end Prism
end PMix.Fixed
