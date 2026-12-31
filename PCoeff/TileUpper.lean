module

public import PCoeff.TileBounds

/-! # A uniform upper cylinder volume bound from the base floor -/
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

theorem upper_poslen (H : C.br.LinearBranches returnMatrix δ)
    (w : Block r A J n) (hn : 0 < n) :
    (coneNormal C.br.base).real (tile w) ≤ δ⁻¹ ^ k * (gauge C M).wt k w := by
  have : NeZero k := C.ne
  have ha := H.cols_word (List.ofFn w)
  have hm : ∀ x ∈ C.br.base, δ * Speed.length (spell w) ≤
      SectionMap.mass (wordMatrix returnMatrix (List.ofFn w)) x := by
    intro x hx
    have he := mass_ge_entries ha.col (H.inside x hx)
    rw [matrix_eq,entries_walk] at he
    rw [matrix_eq]
    exact he
  have hu := upper_real (A:=wordMatrix returnMatrix (List.ofFn w)) H.simple (by rw [← C.br.U_nil]; exact C.br.U_measurable H.compact [])
    (by rw [H.image]; exact C.br.U_measurable H.compact _) ha.det
    (mul_pos H.positive (Speed.length_pos _)) hm
  rw [H.image, mul_inv,mul_pow] at hu
  rw [C.tile_eq,weight_formula C M w hn,coneNormal_real,
    inv_mul_le_iff₀ (coneVolume_real_pos C.base_pos),mul_comm ((coneVolume k).real _)]
  exact hu

theorem tile_upper (H : C.br.LinearBranches returnMatrix δ) (w : Block r A J n) :
    (coneNormal C.br.base).real (tile w) ≤ (1+δ⁻¹ ^ k) * (gauge C M).wt k w := by
  have hδ := H.positive
  by_cases he : n = 0
  · subst n
    rw [C.tile_eq,List.ofFn_zero,C.br.U_nil,coneNormal_base C.base_pos]
    change 1 ≤ (1+δ⁻¹ ^ k) * exp (-(k:ℝ)*roof 0 w)
    rw [roof_zero,mul_zero,exp_zero,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  exact (upper_poslen C M H w (by omega)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) ((gauge C M).wt_pos _ _).le)

end Return

end PMix.Fixed
