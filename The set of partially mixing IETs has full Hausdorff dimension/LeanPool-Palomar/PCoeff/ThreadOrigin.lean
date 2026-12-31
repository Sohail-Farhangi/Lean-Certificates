module

public import PCoeff.ThreadPatch

/-! # An artificial continuation and the shift of origin -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial.Plant LocalTest
variable {α ι : Type} {f : ι → Bundle α} {Y : ℤ → Bundle α}
  {ω : ℕ → ι} {i : ℤ} {m : ℕ} {b : Bool}


def extend (f : ι → Bundle α) (b : Bool) (ω : ℕ → ι) (i : ℤ) :=
  f (ω (if b then (-i-1).toNat else i.toNat))

theorem along_extend (f : ι → Bundle α) (b : Bool) (ω : ℕ → ι) :
    Along (extend f b ω) f 0 b ω := by
  intro j
  unfold extend index
  cases b <;> congr 2 <;> simp

theorem start (Y : ℤ → Bundle α) (b : Bool) (i : ℤ) (m : ℕ) :
    seam Y (beginAt b i m) =
      beginAt b (seam Y i) (patch Y (beginAt b i m) m).length := by
  cases b
  · rfl
  have he := seams Y (i-m) m
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

end Thread

end PMix.Fixed
