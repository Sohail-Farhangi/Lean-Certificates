module

public import PCoeff.AbsoluteGrid

/-! # Coordinate inclusion and restriction matrices -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)


abbrev dim := Fintype.card B.support
def labels : Fin B.dim ≃ B.support := (Fintype.equivFin B.support).symm
def idx (j : Fin B.dim) := (B.labels j).val

theorem idx_mem (j) : B.idx j ∈ B.support := (B.labels j).property
theorem idx_inj : Function.Injective B.idx :=
  fun _ _ h ↦ B.labels.injective (Subtype.ext h)

theorem idx_cover (hi : i ∈ B.support) : ∃ j, B.idx j = i :=
  ⟨B.labels.symm ⟨i,hi⟩,congrArg Subtype.val (B.labels.apply_symm_apply _)⟩

def inc : Matrix (Fin k) (Fin B.dim) ℝ :=
  of fun i j ↦ if i = B.idx j then 1 else 0

theorem inc_row (x : Fin k → ℝ) (j : Fin B.dim) : (x ᵥ* B.inc) j = x (B.idx j) := by
  simp [vecMul,dotProduct,inc]

theorem inc_col (v : Fin B.dim → ℝ) (j) : (B.inc *ᵥ v) (B.idx j) = v j := by
  simp [mulVec,dotProduct,inc,B.idx_inj.eq_iff]

theorem inc_in (v : Fin B.dim → ℝ) : Within B.support (B.inc *ᵥ v) := by
  intro i hi
  have hn (j) : i ≠ B.idx j := fun h ↦ hi (h.symm ▸ B.idx_mem j)
  simp [mulVec,dotProduct,inc,hn]

theorem inc_inj : Function.Injective (fun v ↦ B.inc *ᵥ v) := by
  intro v w h
  exact funext fun j ↦ (B.inc_col v j).symm.trans ((congrFun h _).trans (B.inc_col w j))

end Frame

end Absolute

end PMix.Fixed
