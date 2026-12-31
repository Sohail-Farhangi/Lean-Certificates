module

public import PCoeff.PlantUnroll

/-! # Reading prescribed blocks and patches in the unrolled history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial.Plant
open Tape PMix.Window Beds
variable {α : Type} {i j l : ℤ} (Y : ℤ → Bundle α)


theorem unroll_block (i : ℤ) :
    part (unroll Y) (seam Y i) (Y i).len = (Y i).word :=
  funext (unroll_read Y i)

theorem unroll_patch (i : ℤ) (n : ℕ) :
    List.ofFn (part (unroll Y) (seam Y i) (patch Y i n).length) = patch Y i n := by
  induction n with
  | zero => simp [patch_zero]
  | succ n ih =>
    rw [patch_add,patch_one,List.length_append,List.length_ofFn,
      part_add,List.ofFn_fin_append,← seams,unroll_block,ih]

theorem seam_move (i j : ℤ) :
    seam (fun l ↦ Y (i+l)) j = seam Y (i+j) - seam Y i := by
  induction j using Int.induction_on with
  | zero => simp [seam_zero]
  | succ j ih =>
    rw [seam_step,ih,← add_assoc,seam_step]
    ring
  | pred j ih =>
    have h := seam_step (fun l ↦ Y (i+l)) (-(j:ℤ)-1)
    rw [sub_add_cancel,ih] at h
    have e := seam_step Y (i+(-(j:ℤ)-1))
    rw [add_assoc,sub_add_cancel] at e
    omega

theorem unroll_move (i t : ℤ) :
    unroll (fun j ↦ Y (i+j)) t = unroll Y (seam Y i + t) := by
  obtain ⟨j,b,rfl⟩ := read_exists (fun j ↦ Y (i+j)) t
  rw [unroll_read,seam_move,← add_assoc,add_sub_cancel,unroll_read]


end Radial.Plant

end PMix.Fixed
