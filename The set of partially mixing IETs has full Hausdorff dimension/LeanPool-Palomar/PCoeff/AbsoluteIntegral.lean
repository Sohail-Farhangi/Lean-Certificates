module

public import PCoeff.AbsoluteProject
public import PMix.LatticeWalk

/-! # The coordinate inclusion gives a primitive sublattice in the dual space -/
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


theorem grid_inc (h : Grid x) : Grid (x ᵥ* B.inc) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨fun i ↦ a (B.idx i),funext fun i ↦ B.inc_row _ i⟩

theorem grid_cut (hp : p.Valid) (h : Grid x) : Grid (B.cut *ᵥ x) := by
  rw [B.cut_apply]
  exact B.grid_inc (B.grid_proj hp h)

theorem integral_cut (hp : p.Valid) (i : Fin k) : Grid (B.cut.col i) := by
  rw [← mulVec_single_one]
  exact B.grid_cut hp ⟨Pi.single i 1,by
    ext j; simp [integerRow,Pi.single_apply]⟩

theorem grid_lift (hp : p.Valid) (v : Fin B.dim → ℝ) : Grid (v ᵥ* B.cut) ↔ Grid v := by
  constructor
  · intro h
    have he := B.grid_inc h
    rwa [vecMul_vecMul,B.cut_inc,vecMul_one] at he
  rintro ⟨a,rfl⟩
  choose u hu using B.integral_cut hp
  refine ⟨fun i ↦ ∑ j, a j * u i j,?_⟩
  funext i
  change integerRow a ⬝ᵥ B.cut.col i = _
  simp only [hu,dotProduct,integerRow,Int.cast_sum,Int.cast_mul]

end Frame

end Absolute

end PMix.Fixed
