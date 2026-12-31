module

public import PMix.LatticeWalk
public import PMix.RowCollapse

/-! # A lattice action on rows also carries integral columns to integral columns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Window PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {M : Square k} {v : Row k}

theorem grid_column (hm : LatticeAction M) (hv : Grid v) : Grid (M *ᵥ v) := by
  have hh (i : Fin k) : Grid (M.row i) := by
    rw [← axis_row]
    apply (hm _).mpr
    refine ⟨Pi.single i 1,?_⟩
    ext j
    simp [axis,integerRow,Pi.single_apply]
  choose a ha using hh
  obtain ⟨b,rfl⟩ := hv
  refine ⟨fun i ↦ a i ⬝ᵥ b,?_⟩
  funext i
  change M.row i ⬝ᵥ integerRow b = ((a i ⬝ᵥ b : ℤ) : ℝ)
  rw [ha]
  simp [integerRow,dotProduct]

theorem column_ne (hm : IsUnit M) (hv : v ≠ 0) : M *ᵥ v ≠ 0 := by
  intro he
  apply hv
  have hh := congrArg (fun z ↦ M⁻¹ *ᵥ z) he
  simpa only [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hm),
    one_mulVec,mulVec_zero] using hh

end Thread

end PMix.Fixed
