module

public import PCoeff.CordKeep

/-! # Rotating a suffix and retaining all unrelated edges -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


def pivotRow (w : Fin k) (B U V : List (Fin k)) := B++w::(U++V)


theorem spare (hn : W.Nodup) (hf : ∀ a, a ∈ W)
    (hs : W = pivotRow w B U V) (ht : D = pivotRow w B V U) (hd : D.Nodup)
    (hu : Terminal U o) (hi : i ≠ w) (hi' : i ≠ o) (h : After W i j) : After D i j := by
  have hm : i ∈ B++[w] ∨ i ∈ U ∨ i ∈ V := by
    have hx := hf i
    simpa [hs,pivotRow,or_assoc] using hx
  rcases hm with hm|hm|hm
  · refine still (A:=[]) (B:=U++V) (E:=[]) (V:=V++U) hn hf ?_ ?_ hd ⟨B,rfl⟩ hm hi h <;>
      simp [hs,ht,pivotRow]
  · refine still (A:=B++[w]) (B:=V) (E:=B++[w]++V) (V:=[]) hn hf ?_ ?_ hd hu hm hi' h <;>
      simp [hs,ht,pivotRow]
  refine keepSuffix (A:=B++[w]++U) (E:=B++[w]) (V:=U) hn hf ?_ ?_ hd hm h <;>
    simp [hs,ht,pivotRow]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
