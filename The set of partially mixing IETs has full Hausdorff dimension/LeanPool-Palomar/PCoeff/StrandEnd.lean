module

public import PCoeff.CordArea

/-! # End letters and the full opposite suffix -/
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


structure End (p : Rows (Fin k)) (w : Fin k) (B C : List (Fin k)) : Prop where
  valid : p.Valid
  top : ∃ A, p.top = A ++ [w]
  bottom : p.bottom = B ++ w::C

theorem End.end_top (h : End p w B C) (x : Fin k → ℝ) :
    tip p.top x w = ∑ m, x m := by
  obtain ⟨A,ha⟩ := h.top
  exact Shape.tip_last h.valid ha x

theorem End.jump (h : End p w B C) (x : Fin k → ℝ) : p.jump x w = -spanLen C x := by
  have ht := h.end_top x
  have hb := h.valid.2.1
  have hc := spanLen_full hb (fun j ↦ (h.valid.2.2 j).2) x
  rw [h.bottom] at hc hb
  rw [spanLen_append] at hc
  change spanLen B x + (x w + spanLen C x) = _ at hc
  rw [Rows.jump,h.bottom,suffix_position hb]
  unfold tip at ht
  linarith

theorem End.height (h : End p w B C) (z : Fin k → ℝ) :
    Suspend.height p z w = spanLen C z := by
  have he := h.jump z
  rw [height_eq,Suspend.up,dn]
  unfold Rows.jump at he
  linarith

end Strand

end Hinge

end Prism
end PMix.Fixed
