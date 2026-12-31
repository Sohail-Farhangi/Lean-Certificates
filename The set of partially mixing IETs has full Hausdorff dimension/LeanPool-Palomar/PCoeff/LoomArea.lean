module

public import PCoeff.LoomUp

/-! # Sharp primitive handle area bound on solitary classes -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {Y : Fin k → ℝ} {e : Arrow (Fin k)}

theorem handle (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (L : Loop q i w) (hl : 2*X i < X w)
    (hz : product ℝ l *ᵥ z ∈ cone p) (h₀ : ∀ i, 0 < height q z i) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ Pi.single w 1) (-X i) ≤ core i w X z := by
  have hX := (h.width_iff.mp hw).1
  have hs := (hf.after h).simple
  rw [← L.exact_at hs h₀ hX (by linarith only [hX i,hl])]
  exact score h hp hf hw (L.jump X) (hX i) hl hz

end Thread

end Hinge

end Prism
end PMix.Fixed
