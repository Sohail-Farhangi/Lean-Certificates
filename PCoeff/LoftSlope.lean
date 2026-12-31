module

public import PCoeff.RelayHeads

/-! # Two propagation laws for finite rank differences -/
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


namespace Loft
variable {α β : ℝ} {M N : ℕ}


theorem below {A : ℝ} (hi : Function.Injective (fun l : ℕ ↦ T^[l] a))
    (h : ∀ i < n, A + rank T j b (T^[i] a) - rank T n a (T^[i] a) ≥ 1)
    (ht : A + rank T j b t - rank T n a t < 0)
    (hs : s ≤ t) :
    A + rank T j b s - rank T n a s ≤ A + rank T j b t - rank T n a t := by
  let S := (Finset.range n).filter fun l ↦ T^[l] a < t
  have he : ¬ S.Nonempty := by
    intro he
    obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun l ↦ T^[l] a) he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    have hm' (l) (hl : l < n) (ht : T^[l] a < t) : T^[l] a ≤ T^[m] a :=
      hmax l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,ht⟩)
    have hc := rank_lip hi h₂.le hm'
    linarith only [hc,h m (Finset.mem_range.mp h₁),ht,rank_mono T j b h₂.le]
  have hz : rank T n a t = 0 :=
    Finset.sum_eq_zero fun l hl ↦ ite_eq_right
      (fun hl' ↦ he ⟨l,Finset.mem_filter.mpr ⟨hl,hl'⟩⟩)
  have hn : 0 ≤ rank T n a s := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    unfold probe
    split <;> norm_num
  linarith only [hn,hz,rank_mono T j b hs]

theorem above {A : ℝ}
    (h : ∀ i < j, 0 ≤ A + rank T j b (T^[i] b) - rank T n a (T^[i] b))
    (ht : A + rank T j b t - rank T n a t < 0)
    (hs : t ≤ s) :
    A + rank T j b s - rank T n a s ≤ A + rank T j b t - rank T n a t := by
  let S := (Finset.range j).filter fun l ↦ t ≤ T^[l] b
  have he : ¬ S.Nonempty := by
    intro he
    obtain ⟨m,hm,hmin⟩ := S.exists_min_image (fun l ↦ T^[l] b) he
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    have hc : rank T j b (T^[m] b) = rank T j b t := by
      apply Finset.sum_congr rfl
      intro l hl
      unfold probe
      have hh := fun h ↦ hmin l (Finset.mem_filter.mpr ⟨hl,h⟩)
      split_ifs <;> grind
    linarith only [hc,h m (Finset.mem_range.mp h₁),ht,rank_mono T n a h₂]
  have hz : rank T j b t = rank T j b s := by
    apply Finset.sum_congr rfl
    intro l hl
    have hc : T^[l] b < t := lt_of_not_ge (fun hv ↦ he ⟨l,Finset.mem_filter.mpr ⟨hl,hv⟩⟩)
    simp [probe,hc,hc.trans_le hs]
  linarith only [hz,rank_mono T n a hs]

end Loft
end Relay
end RankBand
end PMix.Fixed
