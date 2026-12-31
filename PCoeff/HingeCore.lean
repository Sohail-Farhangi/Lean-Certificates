module

public import PCoeff.HingeGood
public import PCoeff.HingeValue
public import PCoeff.EdgeSoleBound

/-! # A one-lap score at a single-winner loop -/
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


variable {y : Fin k → ℝ}
def core (i w : Fin k) (x z : Fin k → ℝ) := x w * z i - x i * z w

theorem Loop.exact_at (L : Loop p i w) (hs : Simple p) (hz : ∀ m, 0 < height p z m)
    (hx : ∀ m, 0 < x m) (hw : x i ≤ x w) :
    value p x z (Pi.single w 1) (-x i) = core i w x z := by
  obtain ⟨A,ht⟩ := L.top
  rw [value,good_one L.valid hs ht hz hx (L.jump x) (hx i).le]
  exact L.weight hx hw z

theorem Loop.estimate (L : Loop q i w) (h : Walk p l q) (hp : p.Valid)
    (hw : Widths l y x) (hs : Simple q) (hz : ∀ m, 0 < height q z m)
    (hc : product ℝ l *ᵥ z ∈ cone p) (ho : w ≠ j) (hx : ∀ m, m ≠ j → x i ≤ x m) :
    |value p y (product ℝ l *ᵥ z) (product ℝ l *ᵥ Pi.single w 1) (-x i) - core i w x z| ≤
      |z j| * gap (-x i) x j := by
  have hx' := (h.width_iff.mp hw).1
  rw [← L.exact_at hs hz hx' (hx w ho)]
  apply sole_bound h hp hw hc
  intro m hm
  rw [abs_neg,abs_of_pos (hx' i)]
  exact hx m hm

end Hinge

end Prism
end PMix.Fixed
