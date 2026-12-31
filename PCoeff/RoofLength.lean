module

public import PCoeff.TileBounds

/-! # Entry sum versus the exponential roof, including the identity -/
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


theorem size_bounds (w : Block r A J n) :
    exp ((gauge C M).roof n w) ≤ Speed.length (spell w) ∧
    Speed.length (spell w) ≤ (k:ℝ)*exp ((gauge C M).roof n w) := by
  have : NeZero k := C.ne
  change exp (roof n w) ≤ _ ∧ _ ≤ (k:ℝ)*exp (roof n w)
  by_cases hn : n = 0
  · subst n
    rw [roof_zero,exp_zero,mul_one,spell_nil]
    have h : Speed.length ([] : List (Arrow (Fin k))) = k := by
      simp [Speed.length,Speed.final_nil]
    rw [h]
    exact ⟨C.large.le,le_rfl⟩
  rw [roof_poslen w (by omega),exp_log (Speed.length_pos _)]
  exact ⟨le_rfl,le_mul_of_one_le_left (Speed.length_pos _).le C.large.le⟩

theorem denom_floor (H : C.br.LinearBranches returnMatrix δ) (w : Block r A J n)
    (hx : x ∈ slice J) :
    δ * exp ((gauge C M).roof n w) ≤ SectionMap.mass (product ℝ (spell w)) x := by
  refine (mul_le_mul_of_nonneg_left (size_bounds C M w).1 H.positive.le).trans ?_
  rw [← entries_walk]
  exact mass_ge_entries (C.loop w).positiveColumns.col (H.inside x hx)

end Return

end PMix.Fixed
