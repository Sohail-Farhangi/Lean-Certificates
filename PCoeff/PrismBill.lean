module

public import PCoeff.PrismKey
public import PCoeff.MosaicValue

/-! # The one-lap price with distinct corrected heights -/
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


open Mosaic

theorem unique_loss (hs : Solitary p) (h : Axis p o w A B) (hi : i ≠ w)
    (x : Fin k → ℝ) :
    Mosaic.mismatch p o w x i = period p w x - x i := by
  have he : Mosaic.mismatch p o w x i + x i + x w = ∑ j, x j := by
    have hj : x i = ∑ j, if j = i then x j else 0 := by simp
    rw [Mosaic.mismatch,hj]
    have hw : x w = ∑ j, if j = w then x j else 0 := by simp
    rw [hw,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = w
    · simp [hj,Ne.symm hi]
    by_cases hh : j = i
    · simp [hh,hi]
    have hn : keyRow p o w j ≠ keyRow p o w i := (injective_key hs h).ne hh
    simp [hj,hh,hn]
  rw [← (rail_of h).last_eq] at he
  exact eq_sub_of_add_eq (add_right_cancel he)

def debit (w : Fin k) (x z : Fin k → ℝ) :=
  ∑ i, if i ≠ w then ((∑ j, x j) - x w - x i) * z i else 0

theorem distinct_penalty (hs : Solitary p) (h : Axis p o w A B) (x z : Fin k → ℝ) :
    penalty p o w x z = debit w x z := by
  have ht : period p w x = (∑ j, x j) - x w := eq_sub_of_add_eq ((rail_of h).last_eq x)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≠ w
  · rw [ite_eq_left hi,ite_eq_left hi,unique_loss hs h hi,ht]
  rw [ite_eq_right hi,ite_eq_right hi]

end Prism
end PMix.Fixed
