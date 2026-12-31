module

public import PCoeff.LiltSlide

/-! # Two disjoint heads fit in a single strip -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


theorem heads (hi : |e| ≤ x i) (hj : L p x j + x j = L p x i)
    (hc : c ≤ |e|) (hu : c ≤ x j) (hv : c ≤ g-x j) (hg : |e| ≤ g/2) :
    ∃ F, MeasurableSet F ∧ F ⊆ strip p x i g e ∧ F ⊆ near p x |e| ∧
      |e|+c ≤ volume.real F := by
  let a := max (L p x j) (L p x i-g+|e|)
  have h₁ : a+c ≤ L p x i := by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hj,hu]) (by linarith only [hc,hg])
  have h₂ : a+c ≤ L p x j+|e| := by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith only [hc]) (by linarith only [hj,hv])
  have h₃ : L p x j ≤ a := le_max_left ..
  have h₄ : L p x i-g+|e| ≤ a := le_max_right ..
  let F := Ico (L p x i) (L p x i+|e|)
  let G := Ico a (a+c)
  refine ⟨F ∪ G,measurableSet_Ico.union measurableSet_Ico,?_,?_,?_⟩
  · refine union_subset (Ico_subset_Ico_left ?_)
      (Ico_subset_Ico h₄ (h₁.trans (le_add_of_nonneg_right (abs_nonneg _))))
    linarith only [hg,abs_nonneg e]
  · refine union_subset ?_ ?_
    · intro t ht
      exact mem_iUnion.mpr ⟨i,⟨ht.1,ht.2.trans_le (add_le_add le_rfl hi)⟩,ht.2⟩
    intro t ht
    exact mem_iUnion.mpr ⟨j,⟨h₃.trans ht.1,ht.2.trans_le (h₁.trans_eq hj.symm)⟩,ht.2.trans_le h₂⟩
  have hd : Disjoint F G := Set.disjoint_left.mpr fun _ hf h ↦ h.2.not_ge (h₁.trans hf.1)
  rw [measureReal_union hd measurableSet_Ico measure_Ico_lt_top.ne measure_Ico_lt_top.ne,
    Real.volume_real_Ico,Real.volume_real_Ico,add_sub_cancel_left,add_sub_cancel_left]
  exact add_le_add (le_max_left ..) (le_max_left ..)

end Lilt
end RankBand
end PMix.Fixed
