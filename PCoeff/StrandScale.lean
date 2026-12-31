module

public import PCoeff.StrandClip

/-! # Homogeneity of the burden in the two sets of coordinates -/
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


theorem clip_scale (hs : 0 < s) (A B : List (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :
    share (piece A (s • x) i)ᶜ (piece B (s • x) j) =
      s * share (piece A x i)ᶜ (piece B x j) := by
  simp only [piece,clip,position_smul,Pi.smul_apply,smul_eq_mul,
    mul_max_of_nonneg _ _ hs.le,mul_min_of_nonneg _ _ hs.le,mul_sub,mul_add,mul_zero]

theorem burden_scale (hs : 0 < s) (p : Rows (Fin k)) (x z : Fin k → ℝ) (t : ℝ)
    (i w : Fin k) : burden p w (s • x) (t • z) i = s*t*burden p w x z i := by
  simp only [burden,Suspend.up,dn,position_smul,cell,clip_scale hs]
  ring

theorem area_scale (p : Rows (Fin k)) (x z : Fin k → ℝ) (s t : ℝ) :
    height p (t • z) ⬝ᵥ (s • x) = s*t*(height p z ⬝ᵥ x) := by
  change row p _ ⬝ᵥ _ = _ * (row p _ ⬝ᵥ _)
  rw [map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

end Strand

end Hinge

end Prism
end PMix.Fixed
