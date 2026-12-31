module

public import PMix.Apart

/-! # Uniform one-frequency bounds from the suffix cascade -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower MeasureTheory Filter Real Finset
open scoped Classical Topology
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ c C β : ℝ} {S : Set ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p N L : ℕ}


theorem interior_mass {b : ℝ} (hb : b < ν.real (Set.Ioo 0 1)) :
    ∃ ε : ℝ, 0 < ε ∧ b < ν.real (apart ε) := by
  let e := fun n : ℕ ↦ 1/((n:ℝ)+1)
  let U := fun n ↦ Set.Icc (e n) (1-e n)
  have hm : Monotone U := by
    intro i j hij
    have he : e j ≤ e i := by unfold e; gcongr
    exact Set.Icc_subset_Icc he (sub_le_sub_left he _)
  have hu : Set.Ioo (0:ℝ) 1 ⊆ ⋃ n, U n := by
    intro t ht
    have h : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,hn'⟩ := ((h.eventually (gt_mem_nhds ht.1)).and
      (h.eventually (gt_mem_nhds (sub_pos.mpr ht.2)))).exists
    exact Set.mem_iUnion.mpr ⟨n,hn.le,le_sub_comm.mpr hn'.le⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
    (tendsto_measure_iUnion_atTop (μ:=ν) hm)
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (hb.trans_le (measureReal_mono hu)))).exists
  refine ⟨e n,by unfold e; positivity,lt_of_lt_of_le hn (measureReal_mono (s₁:=U n) ?_)⟩
  intro t h
  change |t| ∈ Set.Icc _ _
  rwa [abs_of_nonneg ((show 0 ≤ e n by unfold e; positivity).trans h.1)]

end PMix.Cascade
