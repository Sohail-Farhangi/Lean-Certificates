module
public import Revision.XQBadge

/-! If differencing does not lower degree, the leading-term label is the translated old label and differs before translation from the pivot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem bend_label {p : Pol} (hp : 0 < p.natDegree) (a : ℤ) :
    label (bend p a) = label p := by rw [label,label,bend_top p a hp,bend_degree]

theorem subtract_label {p : Pol} (hp : b.natDegree ≤ p.natDegree)
    (hr : b.natDegree ≤ (p-b).natDegree) :
    label (p-b) = transport b (label p) := by
  have he : (p-b).natDegree = p.natDegree := by
    rcases hp.eq_or_lt with h|h
    · exact le_antisymm (Lifting.Averaging.Degree.minus le_rfl hp) (h ▸ hr)
    exact natDegree_sub_eq_left_of_natDegree_lt h
  by_cases h : p.natDegree = b.natDegree
  · simp only [transport,label,leadingCoeff,he,coeff_sub,h,↓reduceIte]
  simp only [transport,label,leadingCoeff,he,coeff_sub,
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hp (Ne.symm h)),sub_zero,h,↓reduceIte]

theorem distinct_label {p : Pol} (hp : b.natDegree ≤ p.natDegree)
    (hr : b.natDegree ≤ (p-b).natDegree) (hn : p-b ≠ 0) : label p ≠ label b := by
  intro h
  have h' := congrArg Prod.snd (subtract_label hp hr)
  rw [h] at h'
  exact leadingCoeff_ne_zero.mpr hn (by simpa [transport,label] using h')


end Katznelson.Progression
end
