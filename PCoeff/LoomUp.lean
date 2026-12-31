module

public import PCoeff.LoomStep

/-! # Iteration of the sharp primitive comparison without full rank -/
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

theorem Start.after (hf : Start p) (h : Walk p l q) : Start q := by
  obtain ⟨u,z,hu,hh,hp,hz⟩ := hf
  exact ⟨u,z,hu,hh,chain hp ⟨l,h⟩,hz⟩

theorem Start.simple (hf : Start p) : Simple p := by
  obtain ⟨u,z,_,hh,hp,_⟩ := hf
  exact hh _ hp

theorem score (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hj : q.jump X w = -d) (hd : 0 < d) (hl : 2*d < X w)
    (hz : product ℝ l *ᵥ z ∈ cone p) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ Pi.single w 1) (-d) ≤
      value q X z (Pi.single w 1) (-d) := by
  induction h generalizing x with
  | nil => rw [hw.2]; rw [show product ℝ ([] : List (Arrow (Fin k))) = 1 by rfl,one_mulVec,one_mulVec]
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hf' : Start r := hf.after (.cons he (.nil _))
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz
    have hi := ih (he.valid hp) hf' hw hj (cone_step (signed he hp _) hz)
    have hh := score_step he h hp hf hs hw hj hd hl hz
    refine le_trans ?_ hi
    conv_lhs => arg 3; rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec]
    exact hh

end Thread

end Hinge

end Prism
end PMix.Fixed
