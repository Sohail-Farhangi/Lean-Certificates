module

public import PCoeff.WardLose

/-! # Simultaneous protection of two marked heads -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


structure Wards (p : Rows (Fin k)) (x : Fin k → ℝ) (i w : Fin k) (d : ℝ) : Prop where
  wide : d ≤ x w
  second : d ≤ x i
  top : Ward p.top p.bottom x w d
  bottom : Ward p.bottom p.top x i d

theorem Wards.back (h : Wards q Y i w d)
    (he : Step p e q) (hp : p.Valid) (hs : WidthStep e x Y) :
    Wards p x i w d ∧ (faced e i w → d ≤ Y e.winner) := by
  have hw := h.wide.trans (width_le hs _)
  have hi := h.second.trans (width_le hs _)
  cases h' : e.side
  · have ha : Ward (q.winning e.side) (q.losing e.side) Y w d := by rw [h']; exact h.top
    have hb : Ward (q.losing e.side) (q.winning e.side) Y i d := by rw [h']; exact h.bottom
    have H := ha.win he hp hs
    have G := hb.lose he hp hs h.second
    rw [h'] at H G
    refine ⟨⟨hw,hi,H,G⟩,?_⟩
    simp only [faced,h',true_and,reduceCtorEq,false_and,or_false]
    rintro rfl
    exact (hb.facing he hp hs).1
  have ha : Ward (q.winning e.side) (q.losing e.side) Y i d := by rw [h']; exact h.bottom
  have hb : Ward (q.losing e.side) (q.winning e.side) Y w d := by rw [h']; exact h.top
  have H := ha.win he hp hs
  have G := hb.lose he hp hs h.wide
  rw [h'] at H G
  refine ⟨⟨hw,hi,G,H⟩,?_⟩
  simp only [faced,h',true_and,reduceCtorEq,false_and,false_or]
  rintro rfl
  exact (hb.facing he hp hs).1

end Strand

end Hinge

end Prism
end PMix.Fixed
