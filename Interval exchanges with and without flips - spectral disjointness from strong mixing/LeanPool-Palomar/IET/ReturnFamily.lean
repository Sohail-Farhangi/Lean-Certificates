module
public import IET.ReturnGaps
public import IET.ReturnBranch
public import IET.CoefficientRecurrence
public import IET.Cdf

/-! # Finite first-return partitions with uniform complexity -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {l r : ℝ}

/-- A partition on which all original-clock iterates are translations up to and
including the first return. No endpoint is required to have a defined itinerary. -/
structure Family (T : ℝ → ℝ) (l r : ℝ) where
  pieces : Finset (ℝ × ℝ)
  height : ℝ × ℝ → ℕ
  pos : ∀ p ∈ pieces, p.1 < p.2
  subset : ∀ p ∈ pieces, cell p ⊆ Ioo l r
  disjoint : (pieces : Set (ℝ × ℝ)).PairwiseDisjoint cell
  cover : ∀ᵐ x ∂uniform, x ∈ Ioo l r → ∃ p ∈ pieces, x ∈ cell p
  first : ∀ p ∈ pieces, ∀ y ∈ cell p, First 0 1 T (Ioo l r) y (height p)
  level : ∀ p ∈ pieces, ∀ k ≤ height p, ∃ d : ℝ, ∀ y ∈ cell p, T^[k] y = y + d

theorem first_ae (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T) (l r : ℝ) :
    ∀ᵐ x ∂uniform, x ∈ Ioo l r → ∃ n, First 0 1 T (Ioo l r) x n := by
  have := uniform_prob
  have hg (i : ℕ) := (h.preserves.iterate i).quasiMeasurePreserving.ae (ho.regular_ae uniform_mem)
  filter_upwards [ae_all_iff.mpr hg, Coefficient.recurrent_hits h.preserves
    (measurableSet_Ioo (a := l) (b := r))] with x hx he
  intro hj
  have hp : ∃ k : ℕ, 0 < k ∧ T^[k] x ∈ Ioo l r := by
    obtain ⟨k,hk,hh⟩ := frequently_atTop.mp (he 0 hj) 1
    exact ⟨k,hk,hh⟩
  classical
  exact ⟨Nat.find hp, ⟨hj,fun i _ => hx i,fun i hl hi he => Nat.find_min hp hi ⟨hl,he⟩⟩,
    (Nat.find_spec hp).1, (Nat.find_spec hp).2⟩

theorem cell_pos {p : ℝ × ℝ} (hp : p.1 < p.2) (hs : cell p ⊆ Ioo (0 : ℝ) 1) :
    0 < uniform (cell p) := by
  rw [uniform, Measure.restrict_apply (show MeasurableSet (cell p) from measurableSet_Ioo),
    inter_eq_self_of_subset_left hs]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hp)

theorem families (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T) :
    ∃ N : ℕ, ∀ l r : ℝ, Ioo l r ⊆ Ioo (0 : ℝ) 1 →
      ∃ D : Family T l r, D.pieces.card ≤ N := by
  classical
  have ha := first_ae h ho
  obtain ⟨F,hf,ht⟩ := ho
  refine ⟨(2 * (F.ncard + 4) + 2)^2, ?_⟩
  intro l r hs
  obtain ⟨B,hB,hn,hb⟩ := barriers h (Ioo l r) ((((hf.insert r).insert l).insert 1).insert 0)
  obtain ⟨P,hP,he⟩ := gaps hB l r
  have hk (p : ℝ × ℝ) (hp : p ∈ P) : ∃ n,
      (∀ y ∈ cell p, First 0 1 T (Ioo l r) y n) ∧
        ∀ k ≤ n, ∃ d : ℝ, ∀ y ∈ cell p, T^[k] y = y + d := by
    have hg := (he p).mp hp
    have hz := cell_pos hg.lt (hg.subset.trans hs)
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ cell p, ∃ n, First 0 1 T (Ioo l r) x n := by
      by_contra! hem
      apply hz.ne'
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ha l r] with x he'
      intro hx
      obtain ⟨n,hn⟩ := he' (hg.subset hx)
      exact hem x hx n hn
    obtain ⟨n,hr⟩ := hx'
    exact ⟨n, branch ht isPreconnected_Ioo hg.subset (fun z hz => hb z (hg.avoids z hz)) hx hr⟩
  choose! H h₁ h₂ using hk
  have hc : ∀ᵐ x ∂uniform, x ∈ Ioo l r → ∃ p ∈ P, x ∈ cell p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero uniform)] with x hx
    intro hxx
    obtain ⟨p,hg,hp⟩ := gap_of_notMem hB hxx hx
    exact ⟨p,(he _).mpr hg,hp⟩
  refine ⟨⟨P,H,fun p hp => ((he p).mp hp).lt, fun p hp => ((he p).mp hp).subset,
    fun p hp q hq hne => ((he p).mp hp).pairwise ((he q).mp hq) hne, hc, h₁,h₂⟩, ?_⟩
  apply hP.trans
  have hle (a b c d : ℝ) :
      (insert a (insert b (insert c (insert d F)))).ncard ≤ F.ncard + 4 := by
    have := ncard_insert_le a (insert b (insert c (insert d F)))
    have := ncard_insert_le b (insert c (insert d F))
    have := ncard_insert_le c (insert d F)
    have := ncard_insert_le d F
    omega
  apply Nat.pow_le_pow_left
  have := hle 0 1 l r
  omega

end
end IET.Return
