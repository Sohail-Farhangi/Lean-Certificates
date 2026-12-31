module

public import PCoeff.Pivot
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Card

/-! # An explicit finite box of integral coefficient matrices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Suspend
open Matrix Finset
variable {k : ℕ} {R : ℝ}

def integers (R : ℝ) := Finset.Icc (-⌈R⌉) ⌈R⌉
def box (k : ℕ) (R : ℝ) : Finset (Matrix (Fin k) (Fin k) ℤ) :=
  (Finset.univ : Finset (Fin k → Fin k → ↥(integers R))).image
    (fun w ↦ Matrix.of fun i j ↦ (w i j).val)

theorem mem_box (F : Matrix (Fin k) (Fin k) ℤ) (h : ∀ i j, |(F i j:ℝ)| ≤ R) :
    F ∈ box k R := by
  have he (i j : Fin k) : F i j ∈ integers R := by
    have h' : |F i j| ≤ ⌈R⌉ := by exact_mod_cast (h i j).trans (Int.le_ceil R)
    exact Finset.mem_Icc.mpr (abs_le.mp h')
  exact Finset.mem_image.mpr ⟨fun i j ↦ ⟨F i j,he i j⟩,mem_univ _,rfl⟩

theorem integers_count (h : 1 ≤ R) : ((integers R).card:ℝ) ≤ 5*R := by
  have hr : (0:ℤ) ≤ ⌈R⌉ := by exact_mod_cast (zero_le_one.trans h).trans (Int.le_ceil R)
  rw [integers,Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [Int.ceil_lt_add_one R,h]

end Suspend

end PMix.Fixed
