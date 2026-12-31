module

public import PCoeff.StrandMove

/-! # The pole determines both periods, independent of the cut -/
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


theorem vertical (h : Walk p l q) (hp : p.Valid) (z : Fin k → ℝ) (w : Fin k) :
    height p z ⬝ᵥ pole l w = height q (undo l z) w := by
  rw [pole,transport_area h hp,dotProduct_single,mul_one]

theorem same (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (h' : Walk p M r) (hw' : Widths M x y) (he : pole M w = pole l w)
    (z : Fin k → ℝ) :
    r.jump y w = q.jump X w ∧ height r (undo M z) w = height q (undo l z) w := by
  rw [← pole_jump h hp hw,← pole_jump h' hp hw',← vertical h hp,← vertical h' hp,he]
  exact ⟨rfl,rfl⟩

theorem first_charge (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (h' : Walk p M r) (hw' : Widths M x y) (he : pole M w = pole l w)
    (hy : X w ≤ y w) (hz : z ∈ cone p)
    (hd : 2*|q.jump X w| < X w) (ha : s - X w * height q (undo l z) w < t) :
    2*|r.jump y w| < y w ∧ s - y w * height r (undo M z) w < t := by
  obtain ⟨h₁,h₂⟩ := same h hp hw h' hw' he z
  rw [h₁,h₂]
  exact ⟨hd.trans_le hy,(sub_le_sub_left
    (mul_le_mul_of_nonneg_right hy (height_nn (undo_cone h hp hz) w)) _).trans_lt ha⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
