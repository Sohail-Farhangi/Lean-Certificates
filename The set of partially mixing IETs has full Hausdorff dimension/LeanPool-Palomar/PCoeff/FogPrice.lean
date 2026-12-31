module

public import PCoeff.MistRival

/-! # Translating a primitive pole hit into flag scarcity -/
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


def Scarce (p : Rows (Fin k)) (z : Fin k → ℝ) (d : ℝ) :=
  ∀ i j, i ≠ j →
    min (Suspend.up p z i) (Suspend.up p z j) + min (dn p z i) (dn p z j) ≤ d

theorem End.scarce (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X) (hl : 2*spanLen C X < X w)
    (h₀ : ∀ i, 0 < Suspend.height q v i) (hz : z ∈ cone p)
    (ha : ∀ i, spanLen C X ≤ x i)
    (hs : Suspend.height p z ⬝ᵥ x - value p x z (pole l w) (-spanLen C X) ≤ u) :
    Scarce p z (u / spanLen C X) := by
  intro i j he
  exact (le_div_iff₀ hd).mpr
    ((L.rival h hp hf hw hd hl h₀ hz he (ha i) (ha j)).trans hs)

end Strand

end Hinge

end Prism
end PMix.Fixed
