module

public import PCoeff.MirrorStart
public import PCoeff.MirrorCost
public import PCoeff.StrandCompare

/-! # The two orientations of the primitive reduction -/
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


theorem flip_good (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (he : q.jump X w = d) (hd : 0 < d)
    (ht : q.bottom = A ++ [w]) (hz : ∀ i, 0 < height q z i)
    (hi : d ≤ b) (hl : 2*b < X w) :
    good p x (c • (product ℝ l *ᵥ Pi.single w 1)) b ⊆
      good p x (product ℝ l *ᵥ Pi.single w 1) d := by
  have hf : (Shape.turn q).jump X w = -d := by
    simp only [Rows.jump,Shape.turn] at he ⊢
    linarith
  have hh := Thread.weaken (Mirror.walk h) (Shape.valid_turn hp) (Mirror.start hr)
    (Mirror.widths h hw) hf hd (Or.inl ht) (z:=-z) (by rw [Mirror.vertical]; exact hz)
    hi hl (c:=c)
  rwa [Mirror.mat,Mirror.matched hp hw.positive,Mirror.matched hp hw.positive] at hh

end Strand

end Hinge

end Prism
end PMix.Fixed
