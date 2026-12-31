module

public import PCoeff.FilNeed
public import PCoeff.HingeFan

/-! # The top successor of the final bottom letter has a large height -/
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

variable {R : ℝ}


theorem after_strong (L : Loop p i w) (ht : After p.top i j) (hz : z ∈ cone p) :
    height p z w ≤ height p z j := by
  rw [L.height_w,height_eq,Suspend.up,ht]
  exact (le_add_of_nonneg_left (hz.1 i)).trans (le_add_of_nonneg_right (hz.2 j))

theorem after_in (L : Loop p i w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (ht : After p.top i j) (hb : p.bottom = B ++ [w,i]) :
    j ∈ B := by
  have hi := (L.valid.2.2 j).2
  rw [hb,List.mem_append] at hi
  refine hi.resolve_right ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl)
  · exact no_swap hk L.valid ho L.top ⟨B++[j],by simpa using hb⟩ ht
      (fun x ↦ (L.link x).symm)
  have hm := ht (1:Fin k → ℝ)
  simp at hm

end Strand

end Hinge

end Prism
end PMix.Fixed
