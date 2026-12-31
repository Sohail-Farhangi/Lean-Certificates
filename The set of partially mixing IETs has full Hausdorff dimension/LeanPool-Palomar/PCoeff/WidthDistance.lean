module

public import PCoeff.WidthBounds

/-! # Lower Lipschitz estimate on the projective width branches -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


def widthMap (w : Block r A J n) := project (product ℝ (spell w))
def den (w : Block r A J n) := SectionMap.mass (product ℝ (spell w))

include C in
theorem inv_width (w : Block r A J n) (x : Space k) :
    undo (spell w) (widthMap w x) = (den w x)⁻¹ • x := by
  rw [widthMap,project,map_smul,cancel' (C.loop w)]
  rfl

theorem width_distance (w : Block r A J n) (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    {B : ℝ} (hb : ∀ z, ‖undo (spell w) z‖ ≤ B * exp ((gauge C M).roof n w) * ‖z‖) :
    dist x y ≤ ((1+k)*k*B) * exp (2*(gauge C M).roof n w) *
      dist (widthMap w x) (widthMap w y) := by
  have ht := recover_dist (a:=den w x) (b:=den w y) hx hy
    (mass_pos (C.loop w).positiveColumns.col hx)
  rw [← inv_width C,← inv_width C,← map_sub] at ht
  refine ht.trans ?_
  have h₀ : 0 ≤ (1+(k:ℝ)) * (k * exp ((gauge C M).roof n w)) := by positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (width_upper C M w hx) (by positivity))
    (hb _) (norm_nonneg _) h₀).trans_eq ?_
  rw [dist_eq_norm,two_mul,exp_add]
  ring

include C in
theorem width_map (w : Block r A J n) (hx : x ∈ simplex k) :
    product ℝ (spell w) *ᵥ x = den w x • widthMap w x := by
  rw [den,widthMap,project,smul_inv_smul₀ (mass_pos (C.loop w).positiveColumns.col hx).ne']

include C in
theorem width_apply (w : Block r A J n) (hx : x ∈ slice J) :
    widthMap w x ∈ slice J ∩ tile w := by
  have h : widthMap w x ∈ tile w := by
    rw [← C.proj]
    exact ⟨x,hx,rfl⟩
  exact ⟨C.contained w h,h⟩

include C in
theorem width_append (u : Block r A J n) (w : Block r A J m) (hx : x ∈ slice J) :
    widthMap (Fin.append u w) x = widthMap u (widthMap w x) := by
  simp only [widthMap,spell_append,product_append,(C.loop w).positiveColumns.compose hx.2]

end Return

end PMix.Fixed
