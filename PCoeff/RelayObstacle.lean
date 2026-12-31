module

public import PCoeff.RankCompare
public import PCoeff.RankRotate

/-! # A rank obstruction for two different return counts -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}

theorem compare (hh : Function.Injective (fun l : ℕ ↦ T^[l] a))
    (h : ∀ l < n, rank T n a (T^[l] a) < rank T j b (T^[l] a)) (t : ℝ) :
    rank T n a t < rank T j b t + 1 := by
  let S := (Finset.range n).filter fun l ↦ T^[l] a < t
  by_cases hs : S.Nonempty
  · obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun l ↦ T^[l] a) hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    have hm' (l) (hl : l < n) (ht : T^[l] a < t) : T^[l] a ≤ T^[m] a :=
      hmax l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,ht⟩)
    have hc := rank_lip hh h₂.le hm'
    linarith only [hc,h m (Finset.mem_range.mp h₁),rank_mono T j b h₂.le]
  have hg : rank T n a t = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (fun he ↦ hs ⟨l,Finset.mem_filter.mpr ⟨hl,he⟩⟩)
  have hu : 0 ≤ rank T j b t := by
    apply Finset.sum_nonneg
    intro l _
    unfold probe
    split <;> norm_num
  linarith

theorem delete (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hl : m+1+l = n+(j+1)) (t : ℝ) :
    rank T l b t - rank T n a t - band a d t =
      rank T j (T (a-d)) t - rank T m (T a) t := by
  have h := rank_split T (m+1) l a t
  rw [hl,rank_split,hb,ha,rank_succ T m,rank_succ T j] at h
  unfold band
  linarith only [h]

theorem obstacle (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hl : n < m+1+l) (hi : Function.Injective (fun l : ℕ ↦ T^[l] (T a)))
    (hh : a-d < t) (ht : t ≤ a) (hc : rank T n a t = rank T l b t)
    (he : ∀ i < m, rank T n a (T^[i+1] a) + band a d (T^[i+1] a) <
      rank T l b (T^[i+1] a)) : False := by
  obtain ⟨j,hj⟩ : ∃ j, m+1+l = n+(j+1) := ⟨m+l-n,by omega⟩
  have hm : ∀ i < m, rank T m (T a) (T^[i] (T a)) <
      rank T j (T (a-d)) (T^[i] (T a)) := by
    intro i h
    have hp := delete ha hb hj (T^[i+1] a)
    rw [← Function.iterate_succ_apply]
    linarith only [hp,he i h]
  have hg := compare hi hm t
  have hh' := delete ha hb hj t
  rw [hc,band_on hh ht] at hh'
  linarith only [hg,hh']

end Relay
end RankBand
end PMix.Fixed
