module

public import PCoeff.LayerWeaken

/-! # Area of the elementary handle bounds every eligible multiple -/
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

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem handle_power (h : Walk p l q) (hp : p.Valid) (hr : Faithful p)
    (hx : ∀ i, 0 < x i) (hw : Widths l x X) (L : Loop q i w)
    (hm : 0 < m) (hl : m*X i+X i < X w) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ i, 0 < height q z i) :
    value p x (product ℝ l *ᵥ z) ((m:ℝ) • (product ℝ l *ᵥ Pi.single w 1)) (-(m*X i))
      ≤ core i w X z := by
  have hd := (h.width_iff.mp hw).1 i
  have hi : X i ≤ (m:ℝ)*X i := le_mul_of_one_le_left hd.le
    (by exact_mod_cast (show 1 ≤ m from hm))
  exact (weight_mono (x:=x) hz (weaken h hp hr hx hw (L.jump X) hd hm hl)).trans
    (handle h hp hr hw L (by linarith only [hi,hl]) hz h₀)

end Rank

end Hinge

end Prism
end PMix.Fixed
