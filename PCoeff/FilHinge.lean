module

public import PCoeff.FilNear
public import PCoeff.MistMissing

/-! # A sharp narrow-label bound for a predecessor in the opposite prefix -/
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


theorem Cheap.hinge (hc : Cheap p w x z u) (L : End p w B C)
    (hx : ∀ j, 0 < x j) (hz : z ∈ cone p) (hi : i ∈ B) (ht : After p.top i w) :
    height p z w * min (x i) (spanLen C x) ≤ u * (height p z ⬝ᵥ x) := by
  have hn := L.valid.2.1
  rw [L.bottom] at hn
  have he : i ≠ w := fun h ↦ hn.disjoint hi (by rw [h]; exact List.mem_cons_self)
  have hd := spanLen_nonneg C hx
  have hh := (two_le (fun j ↦ burden p w x z j) (fun j ↦ burden_pos hz x w j) he).trans hc.2.2.2
  rw [L.before hx hi hd,L.winner hx (by linarith only [hd,hc.length L hx])] at hh
  refine le_trans ?_ hh
  rw [height_eq,add_mul]
  exact add_le_add (mul_le_mul (L.prev_le hi ht hz) (min_le_left _ _)
      (le_min (hx i).le hd) (height_nn hz i))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (hz.2 w))

end Strand

end Hinge

end Prism
end PMix.Fixed
