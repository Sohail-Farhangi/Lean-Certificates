module
public import IET.ReturnArea
public import IET.Sweep

/-! # Shrinking bases with a uniform lower bound on every scaled return time -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace IET.Return
noncomputable section
open Compress

variable {T : ℝ → ℝ} {l r : ℝ}
theorem pigeon {ι : Type*} {S : Finset ι} {w : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : c ≤ ∑ i ∈ S, w i) {N : ℕ} (hn : S.card ≤ N) :
    ∃ i ∈ S, c / ((N : ℝ) + 1) ≤ w i := by
  have h : S.Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty] at hs
    exact hc.not_ge hs
  obtain ⟨i,hi,hm⟩ := S.exists_max_image w h
  have hw : c ≤ S.card * w i := hs.trans (by
    simpa using Finset.sum_le_sum (s := S) (f := w) (g := fun _ => w i) hm)
  have hpos : 0 ≤ w i := by
    by_contra! he
    exact hc.not_ge (hw.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he.le))
  refine ⟨i,hi,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  have hle : (S.card : ℝ) ≤ N := by exact_mod_cast hn
  exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) hpos)

theorem large_sweep (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    {f : Lp ℂ 2 uniform} (hl : Live h.preserves f) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ r - l ≤ 2*ε ∧
      c ≤ uniform.real (sweep T (Ioo l r)) := by
  classical
  have := uniform_prob
  obtain ⟨F,hF,ht⟩ := ho
  refine ⟨1 / ((F.ncard : ℝ) + 1), by positivity, ?_⟩
  intro ε hε
  let J (z : ℝ) := Ioo (max 0 (z - ε)) (min 1 (z + ε))
  have hh (k : ℕ) := (h.preserves.iterate k).quasiMeasurePreserving.ae uniform_mem
  have he : (⋃ z ∈ hF.toFinset, sweep T (J z)) =ᵐ[uniform] univ := by
    filter_upwards [hl.sweep ht uniform_mem hε, ae_all_iff.mpr hh] with x hx hb
    apply propext
    obtain ⟨z,hz,k,hk⟩ := hx
    rw [Real.dist_eq,abs_lt] at hk
    refine iff_of_true (mem_iUnion₂.mpr ⟨z,hF.mem_toFinset.mpr hz,k,?_,?_⟩) trivial
    · exact max_lt (hb k).1 (by linarith)
    · exact lt_min (hb k).2 (by linarith)
  have hs : 1 ≤ ∑ z ∈ hF.toFinset, uniform.real (sweep T (J z)) := by
    have hz : uniform.real (⋃ z ∈ hF.toFinset, sweep T (J z)) = 1 := by
      rw [measureReal_def, measure_congr he, measure_univ, ENNReal.toReal_one]
    exact hz.ge.trans (measureReal_biUnion_finset_le _ _)
  have hn : hF.toFinset.card ≤ F.ncard := by rw [← ncard_coe_finset, hF.coe_toFinset]
  obtain ⟨z,_,hz⟩ := pigeon zero_lt_one hs hn
  exact ⟨_,_, le_max_left 0 (z-ε), min_le_left 1 (z+ε), by
    linarith [min_le_right (1:ℝ) (z+ε),le_max_right (0:ℝ) (z-ε)],hz⟩

theorem cell_length {p : ℝ × ℝ} (hp : p.1 < p.2) (hs : cell p ⊆ Ioo (0 : ℝ) 1) :
    uniform.real (cell p) = p.2 - p.1 := by
  rw [uniform, measureReal_restrict_apply (show MeasurableSet (cell p) from measurableSet_Ioo),
    inter_eq_self_of_subset_left hs]
  exact Real.volume_real_Ioo_of_le hp.le

theorem bounds {p : ℝ × ℝ} (hp : p.1 < p.2) (hs : cell p ⊆ Ioo l r) :
    l ≤ p.1 ∧ p.2 ≤ r :=
  (Ioo_subset_Ioo_iff hp).mp hs

/-- A uniform choice of a second inducing interval. -/
theorem controlled (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    {f : Lp ℂ 2 uniform} (hl : Live h.preserves f) :
    ∃ (N : ℕ) (b : ℝ), 0 < b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (u v : ℝ) (D : Family T u v), 0 ≤ u ∧ v ≤ 1 ∧ u < v ∧ v - u ≤ ε ∧
        D.pieces.card ≤ N ∧ ∀ p ∈ D.pieces, b ≤ (v-u) * D.height p := by
  obtain ⟨N,hN⟩ := families h ho
  obtain ⟨c,hc,hs⟩ := large_sweep h ho hl
  refine ⟨N, c / ((N : ℝ)+1), by positivity, ?_⟩
  intro ε hε
  obtain ⟨l,r,h₁,h₂,h₃,h₄⟩ := hs (ε/2) (half_pos hε)
  have hj : Ioo l r ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo h₁ h₂
  obtain ⟨E,he⟩ := hN l r hj
  rw [E.total_area h.preserves] at h₄
  obtain ⟨p,hp,hb⟩ := pigeon hc h₄ he
  have hsub := (E.subset p hp).trans hj
  have hlt := E.pos p hp
  have hu := bounds hlt hsub
  have hv := bounds hlt (E.subset p hp)
  obtain ⟨D,hd⟩ := hN p.1 p.2 hsub
  refine ⟨p.1,p.2,D, hu.1, hu.2, hlt, by linarith [hv.1,hv.2], hd, ?_⟩
  intro q hq
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr (D.pos q hq)
  have hq' := D.first q hq x hx
  have hp' := E.first p hp x hq'.start
  have he' : E.height p ≤ D.height q := le_of_not_gt fun he'' =>
    hp'.avoids (D.height q) hq'.pos he'' (E.subset p hp hq'.hit)
  rw [cell_length hlt hsub, mul_comm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he') (sub_nonneg.mpr hlt.le))

end
end IET.Return
