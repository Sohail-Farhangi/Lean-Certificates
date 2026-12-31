module

public import PCoeff.CycleLift

/-! # Skew duality and disjoint itinerary counts -/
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

namespace Arc


theorem dual (hp : p.Valid) (x v : Fin k → ℝ) :
    p.jump x ⬝ᵥ v = height p v ⬝ᵥ x := by
  have he : form p *ᵥ v = -height p v := by
    rw [← vecMul_transpose,skew hp,vecMul_neg,applied]
  rw [← neg_inj,← neg_dotProduct,← height_jump,← applied,← dotProduct_mulVec,he,dotProduct_neg,dotProduct_comm]

theorem perpendicular (hp : p.Valid) (v : Fin k → ℝ) : height p v ⬝ᵥ v = 0 := by
  have he := dual hp v v
  rw [height_jump,neg_dotProduct] at he ⊢
  linarith

theorem silent (hp : p.Valid) (hv : ∀ j, 0 ≤ v j) (hh : ∀ j, 0 ≤ height p v j)
    (hi : 0 < v i) : height p v i = 0 := by
  have hx := Finset.single_le_sum (s:=Finset.univ) (f:=fun m ↦ height p v m * v m)
    (fun j _ ↦ mul_nonneg (hh j) (hv j)) (Finset.mem_univ i)
  exact le_antisymm (nonpos_of_mul_nonpos_left (hx.trans_eq (perpendicular hp v)) hi) (hh i)

theorem side_eq (hp : p.Valid) (hv : ∀ j, 0 ≤ v j) (hh : ∀ j, 0 ≤ height p v j)
    (hi : 0 < v i) : position p.top v i = position p.bottom v i := by
  have h := silent hp hv hh hi
  rw [height_eq,Suspend.up,dn] at h
  linarith

end Arc

end Strand

end Hinge

end Prism
end PMix.Fixed
