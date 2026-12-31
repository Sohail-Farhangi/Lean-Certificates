module

public import PCoeff.CordWeaken
public import PCoeff.LayerWeight

/-! # Sharp handle bound for multiple returns on solitary charts -/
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

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem handle_power (h : Walk p l q) (hp : p.Valid) (hr : Start p)
    (hw : Widths l x X) (L : Loop q i w)
    (hm : 0 < m) (hl : 2*(m*X i) < X w) (hz : product ℝ l *ᵥ z ∈ cone p)
    (h₀ : ∀ i, 0 < height q z i) :
    value p x (product ℝ l *ᵥ z) ((m:ℝ) • (product ℝ l *ᵥ Pi.single w 1)) (-(m*X i))
      ≤ core i w X z := by
  have hd := (h.width_iff.mp hw).1 i
  have hi : X i ≤ (m:ℝ)*X i := le_mul_of_one_le_left hd.le
    (by exact_mod_cast (show 1 ≤ m from hm))
  obtain ⟨A,ha⟩ := L.top
  exact (weight_mono (x:=x) hz (weaken h hp hr hw (L.jump X) hd (Or.inl ha) h₀ hi hl)).trans
    (handle h hp hr hw L (by linarith only [hi,hl]) hz h₀)

end Thread

end Hinge

end Prism
end PMix.Fixed
