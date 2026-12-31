module

public import PCoeff.RankLip

/-! # Testing a strict one-unit estimate only at interior orbit points -/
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


theorem rank_compare (hh : Function.Injective (fun l : ℕ ↦ T^[l] a))
    (h : ∀ l < n, rank T n a (T^[l] a) < rank T n b (T^[l] a)) (t : ℝ) :
    rank T n a t < rank T n b t + 1 := by
  let S := (Finset.range n).filter fun l ↦ T^[l] a < t
  by_cases hs : S.Nonempty
  · obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun l ↦ T^[l] a) hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    have hm' (l) (hl : l < n) (ht : T^[l] a < t) : T^[l] a ≤ T^[m] a :=
      hmax l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,ht⟩)
    have hc := rank_lip hh h₂.le hm'
    linarith only [hc,h m (Finset.mem_range.mp h₁),rank_mono T n b h₂.le]
  have hg : rank T n a t = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (fun he ↦ hs ⟨l,Finset.mem_filter.mpr ⟨hl,he⟩⟩)
  have hu : 0 ≤ rank T n b t := by
    apply Finset.sum_nonneg
    intro l _
    unfold probe
    split <;> norm_num
  linarith

end RankBand

end PMix.Fixed
