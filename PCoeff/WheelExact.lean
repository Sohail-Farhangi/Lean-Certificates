module

public import PCoeff.WheelPath

/-! # Exact cost for an arbitrary lifted block -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Wheel
variable {P Q J : List (Fin k)}

theorem exact_block (L : Loop q i w) (hu : q.top = A ++ i::(J ++ [w]))
    (hv : Lifted J z) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hl : 2*X i < X w) (h₀ : ∀ m, 0 < height q z m)
    (hz : product ℝ l *ᵥ z ∈ cone p) :
    value p x (product ℝ l *ᵥ z) (pole l w) (-X i) = core i w X z := by
  have hx := (h.width_iff.mp hw).1
  have hd := hx i
  have hb : X i ≤ X w := by linarith
  have hs := hf.after h
  have ht : Paired (good q X (Pi.single w 1) (-X i)) q X i w (X i) := by
    obtain ⟨A,ha⟩ := L.top
    rw [good_one L.valid hs.simple ha h₀ hx (L.jump X) hd.le]
    have hr := loop_heads L hx hb (t:=X i) ⟨hd.le,le_rfl⟩
    exact ⟨fun m hm ↦ (hr m).1.trans (ite_eq_right hm),fun m hm ↦ (hr m).2.trans (ite_eq_right hm)⟩
  exact (no_charge h hp hf hw (L.jump X) hd hl hz
    (Or.inr ⟨le_rfl,hb,by
      obtain ⟨B,hB⟩ := L.bottom
      exact ⟨A,B,[],J,hu,hB,hv,by simp⟩⟩) ht).2.2.trans (L.exact_at hs.simple h₀ hx hb)


end Wheel

end Strand

end Hinge

end Prism
end PMix.Fixed
