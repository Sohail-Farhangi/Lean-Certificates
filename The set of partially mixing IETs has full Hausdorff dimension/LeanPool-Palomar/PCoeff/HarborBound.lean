module

public import PCoeff.HarborSingle

/-! # The single-visit estimate for an ordinary power -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}


theorem single_bound (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (s : ℝ) (n : ℕ) :
    volume.real (base x ∩ single (p.iet x) (seam (p.iet x) (base x) d) n) ≤
      d + 2 * volume.real (errorSet p x n s) := by
  let B := errorSet p x n s
  let G := (fun a ↦ a + -d) ⁻¹' B
  have hb : volume B ≠ ∞ := measure_ne_top_of_subset (fun _ h ↦ h.1) (finite_base x)
  have hg : volume G = volume B := measure_preimage_add_right _ _ _
  have ht : volume (B ∪ G) < ∞ := measure_union_lt_top hb.lt_top (hg ▸ hb.lt_top)
  have hi : volume (Ico 0 d ∪ (B ∪ G)) < ∞ :=
    measure_union_lt_top measure_Ico_lt_top ht
  have he : base x ∩ single (p.iet x) (seam (p.iet x) (base x) d) n ⊆
      Ico 0 d ∪ (B ∪ G) := by
    rintro a ⟨ha,h⟩
    by_cases hl : a < d
    · exact Or.inl ⟨ha.1,hl⟩
    right
    have hm : a-d ∈ base x := ⟨sub_nonneg.mpr (not_lt.mp hl),(sub_le_self _ hd).trans_lt ha.2⟩
    by_contra hbad
    have hu : (p.iet x)^[n] a = a+s := by
      by_contra hv
      exact hbad (Or.inl ⟨ha,hv⟩)
    have hv : (p.iet x)^[n] (a-d) = a-d+s := by
      by_contra hw
      apply hbad
      right
      change a + -d ∈ errorSet p x n s
      rw [← sub_eq_add_neg]
      exact ⟨hm,hw⟩
    exact single_break (hp.iet_mapsTo hx) (hp.iet_injOn hx) hm
      (by rw [hu,hv]; ring) h
  refine (measureReal_mono he hi.ne).trans ((measureReal_union_le _ _).trans ?_)
  rw [Real.volume_real_Ico,sub_zero,max_eq_left hd,two_mul]
  apply add_le_add_right
  exact (measureReal_union_le B G).trans_eq (by simp only [Measure.real,hg,B])

end Harbor
end RankBand
end PMix.Fixed
