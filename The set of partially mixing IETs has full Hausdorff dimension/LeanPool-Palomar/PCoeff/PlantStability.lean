module

public import PCoeff.PlantUnroll

/-! # Coordinatewise stability of reading a bilateral history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial.Plant
open Tape PMix.Window Beds
variable {α : Type} {i j l : ℤ} (Y : ℤ → Bundle α)


variable {Ω : Type*} {F : Filter Ω} {Z : Ω → ℤ → Bundle α}
  (h : ∀ i, ∀ᶠ v in F, Z v i = Y i)
include h

theorem patch_stable (i : ℤ) (n : ℕ) : ∀ᶠ v in F, patch (Z v) i n = patch Y i n := by
  induction n with
  | zero => simp [patch_zero]
  | succ n ih =>
    filter_upwards [ih,h (i+n)] with v hv hw
    rw [patch_add,patch_add Y,patch_one,patch_one,hv,hw]

theorem seam_stable (i : ℤ) : ∀ᶠ v in F, seam (Z v) i = seam Y i := by
  filter_upwards [patch_stable Y h 0 i.toNat,patch_stable Y h i (-i).toNat] with v hv hw
  rw [seam,seam,hv,hw]

omit h in
theorem read_equal (X : ℤ → Bundle α) (i : ℤ) (b : Fin (Y i).len)
    (he : X i = Y i) (hs : seam X i = seam Y i) :
    unroll X (seam Y i + b) = (Y i).word b := by
  rw [← hs]
  revert b
  rw [← he]
  exact unroll_read X i

theorem unroll_stable (t : ℤ) : ∀ᶠ v in F, unroll (Z v) t = unroll Y t := by
  obtain ⟨i,b,rfl⟩ := read_exists Y t
  filter_upwards [h i,seam_stable Y h i] with v hv hs
  exact (read_equal Y (Z v) i b hv hs).trans (unroll_read Y i b).symm


end Radial.Plant

end PMix.Fixed
