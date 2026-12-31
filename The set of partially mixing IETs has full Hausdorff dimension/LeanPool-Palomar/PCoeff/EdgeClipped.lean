module

public import PCoeff.EdgeTransfer

/-! # A clipped length is enough to bound the change in overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {s c d : ℝ} {v : Fin k → ℝ}


theorem overlap_diff (hG : MeasurableSet G) {F : Set ℝ} (hF : MeasurableSet F)
    (h : ∀ t ∈ Ico a b, c ≤ t → (t ∈ G ↔ t ∈ F)) (hab : a ≤ b) :
    |share G (Ico a b) - share F (Ico a b)| ≤ min b c - min a c := by
  let z := max a (min b c)
  have ha : a ≤ z := le_max_left _ _
  have hb : z ≤ b := max_le hab (min_le_left _ _)
  have he : G ∩ Ico z b = F ∩ Ico z b := by
    ext t
    rw [mem_inter_iff,mem_inter_iff]
    refine and_congr_left fun ht ↦ h _ ⟨ha.trans ht.1,ht.2⟩ ?_
    exact (min_le_iff.mp ((le_max_right _ _).trans ht.1)).resolve_left ht.2.not_ge
  have ht (S : Set ℝ) : share S (Ico a z) ∈ Icc 0 (z-a) := by
    refine ⟨measureReal_nonneg,(measureReal_mono inter_subset_right (by simp)).trans_eq ?_⟩
    rw [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr ha)]
  have hd : z-a = min b c - min a c := by
    unfold z
    rcases le_total a c with hac|hac
    · rw [max_eq_right (le_min hab hac),min_eq_left hac]
    · rw [min_eq_right (hac.trans hab),min_eq_right hac,max_eq_left hac,sub_self,sub_self]
  rw [← Ico_union_Ico_eq_Ico ha hb,share_ico hG,share_ico hF,
    show share G (Ico z b) = share F (Ico z b) by rw [share,he,share],
    add_sub_add_right_eq_sub,← hd]
  rw [abs_le]
  constructor <;> linarith only [(ht G).1,(ht G).2,(ht F).1,(ht F).2]

end Edge
end PMix.Fixed
