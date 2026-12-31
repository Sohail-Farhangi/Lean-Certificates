module

public import PCoeff.StrandParts

/-! # Terminal burden bounds a whole multiple at the old section -/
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


theorem End.compare (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X) (hi : spanLen C X ≤ b)
    (hl : 2*b < X w) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ i, 0 < Suspend.height q z i) (c : ℝ) :
    value p x (product ℝ l *ᵥ z) (c • (product ℝ l *ᵥ Pi.single w 1)) (-b)
      ≤ weight q X z (cell q w X) := by
  obtain ⟨A,ha⟩ := L.top
  have hh := Thread.weaken h hp hr hw (L.jump X) hd (Or.inl ha) h₀ hi hl (c:=c)
  have hm := Thread.score h hp hr hw (L.jump X) hd (by linarith only [hi,hl]) hz
  have hu := good_one L.valid (hr.after h).simple ha h₀ (h.width_iff.mp hw).1 (L.jump X) hd.le
  conv_rhs at hm => rw [value,hu]
  exact (Rank.weight_mono (x:=x) hz hh).trans hm

theorem End.cost (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X) (hi : spanLen C X ≤ b)
    (hl : 2*b < X w) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ i, 0 < Suspend.height q z i) (c : ℝ) :
    ∑ j, burden q w X z j ≤ Suspend.height p (product ℝ l *ᵥ z) ⬝ᵥ x -
      value p x (product ℝ l *ᵥ z) (c • (product ℝ l *ᵥ Pi.single w 1)) (-b) := by
  rw [burden_sum (h.width_iff.mp hw).1]
  apply sub_le_sub _ (L.compare h hp hr hw hd hi hl hz h₀ c)
  rw [(h.width_iff.mp hw).2,transport_area h hp,cancel' h]

end Strand

end Hinge

end Prism
end PMix.Fixed
