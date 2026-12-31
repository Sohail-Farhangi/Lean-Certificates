module

public import PCoeff.FilDue
public import PCoeff.HingeCore

/-! # Exact primitive comparison in a one-narrow-letter chamber -/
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

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


theorem one_narrow (L : Loop q i w) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hl : 2*X i < X w) (h₀ : ∀ m, 0 < height q z m)
    (hb : ∀ m, m ≠ j → X i ≤ X m) (ht : X j < X i) (hz : product ℝ l *ᵥ z ∈ cone p) :
    value p x (product ℝ l *ᵥ z) (pole l w) (-X i) + due l i j w X z = core i w X z := by
  induction h generalizing x with
  | nil =>
    have hx := hw.1
    rw [hw.2] at hx ⊢
    rw [pole,show product ℝ ([] : List (Arrow (Fin k))) = 1 by rfl,one_mulVec,one_mulVec,
      due,ite_eq_right (billed_none (by simp)),add_zero]
    exact L.exact_at hf.simple h₀ hx (by linarith only [hl,hx i])
  | @cons p r q e l he h ih =>
    obtain ⟨Y,hs,hw⟩ := hw
    have hr := he.valid hp
    have hf' : Start r := hf.after (.cons he (.nil _))
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz ⊢
    rw [due_step L h hr hf' hw hl h₀ hb ht,← add_assoc,
      correct he h hp hf hs hw (L.jump X) ((h.width_iff.mp hw).1 i) hl hz]
    exact ih L hr hf' hw h₀ (cone_step (signed he hp _) hz)

end Strand

end Hinge

end Prism
end PMix.Fixed
