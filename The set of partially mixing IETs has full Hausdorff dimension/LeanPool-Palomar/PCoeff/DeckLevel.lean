module

public import PCoeff.DeckPrice

/-! # Choosing a symbolic level for a ball of arbitrary radius -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

theorem level {r A c ε : ℝ} (ha : 0 < A) (hc : 0 ≤ c)
    (ht : c ≤ ε*A) (hr : 0 < r) (hu : r ≤ 1) (N : ℕ) :
    ∃ m ≥ N, exp (-A*m) ≤ r ∧
      exp (c*m) ≤ exp (c*(N+1)) * r^(-ε) := by
  let t := -log r / A
  have hh : 0 ≤ t := div_nonneg (neg_nonneg.mpr (log_nonpos hr.le hu)) ha.le
  have hlo := (div_le_iff₀ ha).mp (Nat.le_ceil t)
  have hhi := Nat.ceil_lt_add_one hh
  refine ⟨N+⌈t⌉₊,Nat.le_add_right _ _,?_,?_⟩
  · rw [← Real.log_le_log_iff (exp_pos _) hr,Real.log_exp,Nat.cast_add]
    linarith only [hlo,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ha.le]
  rw [Real.rpow_def_of_pos hr,← exp_add,exp_le_exp,Nat.cast_add]
  have hv := mul_le_mul_of_nonneg_right ht hh
  have he : ε*A*t = ε * (-log r) := by
    unfold t
    field_simp
  rw [he] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hhi.le hc]

end Deck

end PMix.Fixed
