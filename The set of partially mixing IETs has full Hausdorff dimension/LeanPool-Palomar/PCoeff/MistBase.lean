module

public import PCoeff.MistSums
public import PCoeff.MistTerminal

/-! # Both terminal sums equal the displacement magnitude -/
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


theorem End.heads (h : End p w B C) (hx : ∀ m, 0 < x m)
    (hl : spanLen C x ≤ x w) :
    Strand.heads (cell p w x) p.top x (spanLen C x) = spanLen C x ∧
    Strand.heads (cell p w x) p.bottom x (spanLen C x) = spanLen C x := by
  constructor
  · simp [Strand.heads,h.head_top hx hl]
  have hn := h.valid.2.1
  rw [h.bottom] at hn
  have hc := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  simp only [Strand.heads,h.head_bot hx hl,← Finset.sum_filter]
  have he : Finset.univ.filter (fun i ↦ i ∈ C) = C.toFinset := by ext; simp
  rw [he,spanLen,List.sum_toFinset x hc]

end Strand

end Hinge

end Prism
end PMix.Fixed
