module

public import PCoeff.MistCompete
public import PCoeff.MistTotal

/-! # A sharp restriction on two wide labels anywhere above the pole -/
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


theorem End.rival (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X) (hl : 2*spanLen C X < X w)
    (h₀ : ∀ i, 0 < Suspend.height q v i) (hz : z ∈ cone p)
    (he : i ≠ j) (hi : spanLen C X ≤ x i) (hj : spanLen C X ≤ x j) :
    (min (Suspend.up p z i) (Suspend.up p z j) + min (dn p z i) (dn p z j)) *
      spanLen C X ≤ Suspend.height p z ⬝ᵥ x - value p x z (pole l w) (-spanLen C X) := by
  have ht := L.total h hp hf hw hd hl h₀
  rw [add_mul,le_sub_iff_add_le']
  exact (add_le_add le_rfl (add_le_add (compete ht.1.le hd hz.1 he hi hj)
    (compete ht.2.le hd hz.2 he hi hj))).trans_eq
      (weight_compl (meas_good ..) p (fun i ↦ ((h.width_iff.mp hw).1 i).trans_le (width_mono hw i)) z)

end Strand

end Hinge

end Prism
end PMix.Fixed
