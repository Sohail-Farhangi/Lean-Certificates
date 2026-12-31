module

public import PCoeff.FogProjection
public import PCoeff.FogWindow

/-! # Every primitive hit with bounded width ratios belongs to the target -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem End.locate (L : End q w B C) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (hd : 0 < spanLen C X)
    (hl : 2*spanLen C X < X w) (h₀ : ∀ i, 0 < Suspend.height q v i)
    (hz : z ∈ cone p) (ha : ∀ i, spanLen C X ≤ x i)
    (hr : 0 < R) (hb : ∀ i, x i ≤ R*spanLen C X)
    (hs : Suspend.height p z ⬝ᵥ x - value p x z (pole l w) (-spanLen C X) ≤
      u * (Suspend.height p z ⬝ᵥ x)) (o : Fin k) :
    (x,z) ∈ bounded p o R u := by
  constructor
  · intro i
    exact ⟨(hb o).trans (mul_le_mul_of_nonneg_left (ha i) hr.le),
      (hb i).trans (mul_le_mul_of_nonneg_left (ha o) hr.le)⟩
  intro i j he
  change duel p i j z * x o ≤ R*u*(Suspend.height p z ⬝ᵥ x)
  have hh := (L.rival h hp hf hw hd hl h₀ hz he (ha i) (ha j)).trans hs
  have hh' : 0 ≤ duel p i j z := add_nonneg (le_min (hz.1 i) (hz.1 j))
    (le_min (hz.2 i) (hz.2 j))
  refine (mul_le_mul_of_nonneg_left (hb o) hh').trans ?_
  rw [mul_left_comm, mul_assoc R u]
  exact mul_le_mul_of_nonneg_left hh hr.le

end Strand

end Hinge

end Prism
end PMix.Fixed
