module

public import PCoeff.ReturnBranch

/-! # Normalized volume is comparable to the top pressure weight -/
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

theorem entries_walk (l : List (Arrow (Fin k))) :
    entries (product ℝ l) = Speed.length l := (Speed.length_eq _).symm

theorem weight_formula (w : Block r A J n) (hn : 0 < n) :
    (gauge C M).wt k w = (Speed.length (spell w))⁻¹ ^ k := by
  have : NeZero k := C.ne
  change exp (-(k:ℝ)*roof n w) = _
  rw [roof_poslen _ hn,neg_mul,exp_neg,exp_nat_mul,exp_log (Speed.length_pos _),inv_pow]

theorem tile_lower (w : Block r A J n) :
    (gauge C M).wt k w ≤ (coneNormal C.br.base).real (tile w) := by
  have : NeZero k := C.ne
  obtain ⟨_,_,H,_⟩ := C.constants
  rw [C.tile_eq]
  by_cases he : n = 0
  · subst n
    rw [List.ofFn_zero,C.br.U_nil,coneNormal_base C.base_pos]
    change exp (-(k:ℝ)*roof 0 w) ≤ 1
    rw [roof_zero,mul_zero,exp_zero]
  refine coneNormal_lower C.base_pos ?_
  rw [weight_formula C M w (by omega)]
  refine H.volume_lower _ (Speed.length_pos _) (fun x hx ↦ ?_)
  rw [matrix_eq,← entries_walk]
  exact mass_le_entries (C.loop w).positiveColumns.col (H.simple hx)

end Return

end PMix.Fixed
