module

public import PCoeff.RankUp
public import PCoeff.HingeCore

/-! # The primitive match score is bounded by the area of the elementary handle -/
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

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {e : Arrow (Fin k)}


theorem handle (h : Walk p l q) (hp : p.Valid) (hf : Faithful p)
    (hw : Widths l x X) (L : Loop q i w) (hl : 2*X i < X w)
    (hz : product ℝ l *ᵥ z ∈ cone p) (h₀ : ∀ i, 0 < height q z i) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ Pi.single w 1) (-X i) ≤ core i w X z := by
  have hX := (h.width_iff.mp hw).1
  have hs := (hf.transport hp h).simple (h.valid hp)
  rw [← L.exact_at hs h₀ hX (by linarith only [hX i,hl])]
  exact score h hp hf hw (L.jump X) (hX i).le hl hz

end Rank

end Hinge

end Prism
end PMix.Fixed
