module

public import PCoeff.Statement

/-! # Basic dimension bounds and change of completion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

theorem pm_sets (π : Equiv.Perm (Fin k)) (g : Bool) (u : ℝ) :
    lengths π g (pm u) = Lebesgue.P π g u := by
  ext x
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨h,a,(Lebesgue.pm_iff (exchange_preserves π h)).mp b⟩
  rintro ⟨h,a,b⟩
  exact ⟨h,a,(Lebesgue.pm_iff (exchange_preserves π h)).mpr b⟩

theorem both_sets (π : Equiv.Perm (Fin k)) (g : Bool) (u : ℝ) :
    lengths π g (both u) = Lebesgue.D π g u := by
  ext x
  constructor
  · rintro ⟨h,a,b,c⟩
    have ht := exchange_preserves π h
    exact ⟨h,a,(Lebesgue.pm_iff ht).mp b,(Lebesgue.pr_iff ht).mp c⟩
  rintro ⟨h,a,b,c⟩
  have ht := exchange_preserves π h
  exact ⟨h,a,(Lebesgue.pm_iff ht).mpr b,(Lebesgue.pr_iff ht).mpr c⟩

theorem D_le_P (k : ℕ) (g : Bool) (u : ℝ) : D k g u ≤ P k g u :=
  dimension_mono _ _ fun _ h ↦ h.1

theorem P_le (hk : 1 ≤ k) : P k g u ≤ ((k-1 : ℕ) : ℝ≥0∞) :=
  dimension_le k hk g _

theorem P_ne_top (hk : 1 ≤ k) : P k g u ≠ ∞ :=
  ne_of_lt ((P_le hk).trans_lt (ENNReal.natCast_lt_top _))

theorem D_ne_top (hk : 1 ≤ k) : D k g u ≠ ∞ :=
  ne_of_lt (((D_le_P k g u).trans (P_le hk)).trans_lt (ENNReal.natCast_lt_top _))

theorem P_anti (k : ℕ) (g : Bool) : Antitone (P k g) := by
  intro u v huv
  apply dimension_mono
  intro T h A B hA hB
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right huv measureReal_nonneg) measureReal_nonneg).trans (h A B hA hB)

end PMix.Fixed
