module

public import PCoeff.MistConserve
public import PCoeff.MistBase

/-! # The motion budget of a terminal pole on every earlier base -/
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


theorem End.total (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X) (hl : 2*spanLen C X < X w)
    (h₀ : ∀ i, 0 < Suspend.height q z i) :
    Strand.heads (good p x (pole l w) (-spanLen C X)) p.top x (spanLen C X) = spanLen C X ∧
    Strand.heads (good p x (pole l w) (-spanLen C X)) p.bottom x (spanLen C X) = spanLen C X := by
  have hc := conserve h hp hf hw (L.jump X) hd hl
  have hx := (h.width_iff.mp hw).1
  obtain ⟨A,ha⟩ := L.top
  rw [good_one L.valid (hf.after h).simple ha h₀ hx (L.jump X) hd.le] at hc
  have ht := L.heads hx (by linarith)
  exact ⟨hc.1.trans ht.1,hc.2.trans ht.2⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
