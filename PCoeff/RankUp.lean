module

public import PCoeff.RankReflect
public import PCoeff.EdgeTravel

/-! # A sharp one-sided score comparison for a primitive wide tower -/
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


theorem score (h : Walk p l q) (hp : p.Valid) (hf : Faithful p)
    (hw : Widths l x X) (hj : q.jump X w = -d) (hd : 0 ≤ d) (hl : 2*d < X w)
    (hz : product ℝ l *ᵥ z ∈ cone p) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ Pi.single w 1) (-d) ≤
      value q X z (Pi.single w 1) (-d) := by
  induction h generalizing x with
  | nil => rw [hw.2]; rw [show product ℝ ([] : List (Arrow (Fin k))) = 1 by rfl,one_mulVec,one_mulVec]
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hf' : Faithful r := hf.transport hp (.cons he (.nil _))
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz
    have hi := ih (he.valid hp) hf' hw hj (cone_step (signed he hp _) hz)
    have hh := score_step he h hp hf hs hw hj hd hl hz
    refine le_trans ?_ hi
    conv_lhs => arg 3; rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec]
    exact hh

end Rank

end Hinge

end Prism
end PMix.Fixed
