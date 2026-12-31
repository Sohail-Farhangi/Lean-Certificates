module

public import PCoeff.FogControl
public import PCoeff.FogArea

/-! # Normalized suspension cover at every earlier wide cut -/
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


theorem End.projection (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hk : 1 ≤ k) (hw : Widths l x X) (hd : 0 < d) (hm : d ≤ spanLen C X)
    (hl : 2*spanLen C X < X w) (h₀ : ∀ i, 0 < Suspend.height q v i)
    (hz : z ∈ cone p) (ha : ∀ i, spanLen C X ≤ x i) (hu : 0 ≤ u)
    (ht : Suspend.height p z ⬝ᵥ x ≤ 1)
    (hs : Suspend.height p z ⬝ᵥ x - value p x z (pole l w) (-spanLen C X) ≤ u) :
    z ∈ mist p (1 / d) (u / d) := by
  have hh := L.scarce h hp hf hw (hd.trans_le hm) hl h₀ hz ha hs
  exact (hh.mono (div_le_div_of_nonneg_left hu hd hm)).mem hk hz
    (cap_height hz ht hd fun i ↦ hm.trans (ha i))

end Strand

end Hinge

end Prism
end PMix.Fixed
