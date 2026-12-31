module

public import PCoeff.Bounds

/-! # Recovering the whole PM dimension from a countable cofinal sequence -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

def cutoffs (i : ℕ) := 1 / ((i:ℝ) + 2)

theorem cutoffs_mem (i : ℕ) : cutoffs i ∈ Ioo (0:ℝ) 1 := by
  unfold cutoffs
  constructor
  · positivity
  rw [div_lt_iff₀ (by positivity : 0 < (i:ℝ)+2)]
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem cutoffs_limit : Tendsto cutoffs atTop (𝓝 (0:ℝ)) := by
  have h : Tendsto (fun i : ℕ ↦ (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop.congr (fun i ↦ (one_div ((i:ℝ)+2)).symm)

theorem P_union (π : Equiv.Perm (Fin k)) (g : Bool) :
    lengths π g hasPM = ⋃ i : ℕ, lengths π g (pm (cutoffs i)) := by
  ext x
  constructor
  · rintro ⟨hx,hg,a,ha,_,hm⟩
    obtain ⟨i,hi⟩ := (cutoffs_limit.eventually (gt_mem_nhds ha)).exists
    refine mem_iUnion.mpr ⟨i,hx,hg,?_⟩
    intro A B hA hB
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi.le measureReal_nonneg) measureReal_nonneg).trans (hm A B hA hB)
  intro h
  obtain ⟨i,hx,hg,hm⟩ := mem_iUnion.mp h
  exact ⟨hx,hg,cutoffs i,(cutoffs_mem _).1,(cutoffs_mem _).2,hm⟩

theorem P_sup (hk : 4 ≤ k) (g : Bool) :
    (⨆ i : ℕ, P k g (cutoffs i)) = ((k-1 : ℕ) : ℝ≥0∞) := by
  have he := (PMix.theoremA k hk g).2
  rw [dimension_eq] at he
  simp_rw [P_union, dimH_iUnion] at he
  rw [iSup_comm] at he
  simpa only [P,dimension_eq] using he

theorem P_limit (hk : 4 ≤ k) (g : Bool) :
    Tendsto (P k g) (𝓝[>] 0) (𝓝 ((k-1 : ℕ) : ℝ≥0∞)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    rw [← P_sup hk g] at ha
    obtain ⟨i,hi⟩ := lt_iSup_iff.mp ha
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (cutoffs_mem i).1)] with u hu
    exact hi.trans_le (P_anti k g hu.le)
  intro b hb
  exact .of_forall fun _ ↦ (P_le (by omega : 1 ≤ k)).trans_lt hb

end PMix.Fixed
