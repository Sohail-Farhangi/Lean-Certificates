module

public import PCoeff.StrandInternal

/-! # A local inequality in the coordinates of the terminal cut -/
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


def Cheap (p : Rows (Fin k)) (w : Fin k) (x z : Fin k → ℝ) (u : ℝ) : Prop :=
  (∃ A, p.top = A ++ [w]) ∧ 0 ≤ ∑ j, z j ∧ 2*|p.jump x w| < x w ∧
    ∑ j, burden p w x z j ≤ u * (height p z ⬝ᵥ x)

def Discount (p : Rows (Fin k)) (w : Fin k) (x z : Fin k → ℝ) (u : ℝ) :=
  Cheap p w x z u ∨ Cheap (Shape.turn p) w x (-z) u

theorem cheap (h : Walk p l q) (hp : p.Valid) (hr : Start p) (hw : Widths l x X)
    (ht : q.top = A ++ [w]) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ j, 0 < height q z j) (hs : 0 ≤ ∑ j, z j)
    (hd : 2*|q.jump X w| < X w)
    (hv : (1-u) * (height p (product ℝ l *ᵥ z) ⬝ᵥ x) ≤
      value p x (product ℝ l *ᵥ z) (pole l w) (q.jump X w)) :
    Cheap q w X z u := by
  have hq := h.valid hp
  have hX := (h.width_iff.mp hw).1
  obtain ⟨B,C,hb,_⟩ := List.eq_append_cons_of_mem (hq.2.2 w).2
  have L : End q w B C := ⟨hq,⟨_,ht⟩,hb⟩
  have hh := negative hq ht hX h₀
  refine ⟨⟨A,ht⟩,hs,hd,?_⟩
  rw [L.jump,neg_lt_zero] at hh
  rw [L.jump] at hv
  rw [L.jump,abs_neg,abs_of_pos hh] at hd
  have hc := L.cost h hp hr hw hh le_rfl hd hz h₀ 1
  rw [one_smul] at hc
  have ha : height p (product ℝ l *ᵥ z) ⬝ᵥ x = height q z ⬝ᵥ X := by
    rw [(h.width_iff.mp hw).2,transport_area h hp,cancel' h]
  rw [← ha]
  unfold pole at hv
  linarith only [hv,hc]

end Strand

end Hinge

end Prism
end PMix.Fixed
