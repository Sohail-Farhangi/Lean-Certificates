module

public import PCoeff.FogAdjacent
public import PCoeff.StrandDebit

/-! # The predecessor must be costly unless it belongs to the final suffix -/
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


theorem End.out (L : End p w B C) (hi : i ∈ B) :
    ∃ j, After p.bottom i j := by
  have hn := L.valid.2.1
  rw [L.bottom] at hn ⊢
  induction C using List.reverseRecOn with
  | nil =>
    have hf : i ∈ B ++ [w] := List.mem_append_left _ hi
    exact next_pos hn hf (fun h ↦ hn.disjoint hi (by rw [h]; exact List.mem_cons_self))
  | append_singleton V j _ =>
    rw [← List.cons_append,← List.append_assoc] at hn ⊢
    exact next_pos hn (List.mem_append_left _ (List.mem_append_left _ hi))
      (fun h ↦ hn.disjoint (List.mem_append_left _ hi) (by rw [h]; exact List.mem_cons_self))

theorem End.prev_le (L : End p w B C) (hi : i ∈ B) (ht : After p.top i w)
    (hz : z ∈ cone p) :
    Suspend.up p z w ≤ Suspend.height p z i := by
  obtain ⟨j,hj⟩ := L.out hi
  have hh := hz.2 j
  rw [dn,hj] at hh
  rw [height_eq,Suspend.up,ht,Suspend.up,dn]
  linarith

end Strand

end Hinge

end Prism
end PMix.Fixed
