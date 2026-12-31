module

public import PCoeff.PrismEnds

/-! # Reduction of the signed form modulo two -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

def Reads (x : ℝ) (b : Bit) : Prop := ∃ m : ℤ, x = m ∧ b = m

theorem Reads.one : Reads 1 1 := ⟨1,by simp,by simp⟩

theorem Reads.zero : Reads 0 0 := ⟨0,by simp,by simp⟩

theorem Reads.minus : Reads (-1) 1 := by
  refine ⟨-1,by norm_num,?_⟩
  rw [Int.cast_neg,Int.cast_one]
  exact eq_neg_of_add_eq_zero_left (cancel_bit 1)

theorem Reads.plus {x y : ℝ} {a b : Bit} (ha : Reads x a) (hb : Reads y b) :
    Reads (x+y) (a+b) := by
  obtain ⟨i,rfl,rfl⟩ := ha
  obtain ⟨j,rfl,rfl⟩ := hb
  exact ⟨i+j,by simp,by simp⟩

theorem Reads.unique {x : ℝ} {a b : Bit} (ha : Reads x a) (hb : Reads x b) : a = b := by
  obtain ⟨i,rfl,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hb
  rw [Int.cast_injective hj]

end Pairs
end Prism
end PMix.Fixed
