module

public import PCoeff.StrandCheap

/-! # Putting the necessary estimate in the canonical orientation -/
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


theorem other_cheap (h : Walk p l q) (hp : p.Valid) (hr : Start p) (hw : Widths l x X)
    (ht : q.bottom = A ++ [w]) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ j, 0 < height q z j) (hs : ∑ j, z j ≤ 0)
    (hd : 2*|q.jump X w| < X w)
    (hv : (1-u) * (height p (product ℝ l *ᵥ z) ⬝ᵥ x) ≤
      value p x (product ℝ l *ᵥ z) (pole l w) (q.jump X w)) :
    Cheap (Shape.turn q) w X (-z) u := by
  have hj : (Shape.turn q).jump X w = -q.jump X w := by
    simp only [Rows.jump,Shape.turn]; ring
  apply cheap (Mirror.walk h) (Shape.valid_turn hp) (Mirror.start hr) (Mirror.widths h hw) ht
  · rw [Mirror.mat,mulVec_neg]
    exact ⟨by rw [Mirror.upper]; exact hz.2,by rw [Mirror.lower]; exact hz.1⟩
  · rw [Mirror.vertical]; exact h₀
  · simpa only [Pi.neg_apply,Finset.sum_neg_distrib,neg_nonneg] using hs
  · rwa [hj,abs_neg]
  rw [Mirror.mat,mulVec_neg,Mirror.vertical,hj,Mirror.cost hp hw.positive,pole,Mirror.mat]
  exact hv

end Strand

end Hinge

end Prism
end PMix.Fixed
