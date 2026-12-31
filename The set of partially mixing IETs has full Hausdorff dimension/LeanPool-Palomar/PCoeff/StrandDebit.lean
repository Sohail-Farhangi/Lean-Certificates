module

public import PCoeff.StrandFactor

/-! # Explicit constraints before the winner and on the opposite prefix -/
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


theorem Cheap.prefix (hc : Cheap p w x z u) (h : End p w B C)
    (hx : ∀ j, 0 < x j) (hz : z ∈ cone p) (hi : i ∈ B) :
    height p z i * x i ≤ u * (height p z ⬝ᵥ x) := by
  rw [← h.before hx hi (spanLen_nonneg C hx)]
  exact hc.piece hz _

theorem Cheap.length (hc : Cheap p w x z u) (h : End p w B C)
    (hx : ∀ j, 0 < x j) : 2*spanLen C x < x w := by
  have ht := hc.2.2.1
  rwa [h.jump,abs_neg,abs_of_nonneg (spanLen_nonneg C hx)] at ht

theorem Cheap.across (hc : Cheap p w x z u) (h : End p w B C)
    (hx : ∀ j, 0 < x j) (hz : z ∈ cone p) :
    dn p z w * spanLen C x ≤ u * (height p z ⬝ᵥ x) := by
  have hh := hc.length h hx
  rw [← h.winner hx (by linarith only [hh,hx w])]
  exact hc.piece hz _

end Strand

end Hinge

end Prism
end PMix.Fixed
