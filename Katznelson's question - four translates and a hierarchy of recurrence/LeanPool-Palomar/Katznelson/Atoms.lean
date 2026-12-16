module
public import Katznelson.Kernel
public import Katznelson.Boxes

/-! The atomic part of a finite measure cannot have small Fourier
coefficients everywhere in every Bohr neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology

variable (μ : Measure Torus) [IsFiniteMeasure μ]

def atoms : Set Torus := {x | 0 < μ {x}}

theorem count_atoms : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) measurable_id

omit [IsFiniteMeasure μ] in
theorem diffuse (x : Torus) : μ.restrict (atoms μ)ᶜ {x} = 0 := by
  by_cases h : x ∈ atoms μ
  · rw [Measure.restrict_apply (measurableSet_singleton _)]
    simp [h]
  exact le_antisymm ((Measure.restrict_le_self) _ |>.trans (not_lt.mp h)) bot_le

theorem atomic_lower (h : 0 < μ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : Box,
      ∀ n ∈ B.region, c ≤ ‖fourier (μ.restrict (atoms μ)) n‖ := by
  classical
  have h0 : (0:Torus) ∈ atoms μ := h
  have hp : 0 < (μ.restrict (atoms μ)).real Set.univ := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.toReal_pos (ne_of_gt (h.trans_le
      (measure_mono (Set.singleton_subset_iff.mpr h0)))) (measure_ne_top _ _)
  let ν := μ.restrict (atoms μ)
  refine ⟨ν.real Set.univ / 2, half_pos hp, ?_⟩
  by_contra! hc
  obtain ⟨α,hα⟩ := (count_atoms μ).exists_eq_range ⟨0,h0⟩
  choose s hs ht using fun n => hc (shrink α n)
  have he := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun i t => ch (s i) t) (f := fun _ => 1) (fun _ => 1)
    (fun _ => (ch_cont _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (ch_norm _ _).le)
    ((ae_restrict_mem (μ := μ) (count_atoms μ).measurableSet).mono fun t hmem => by
      rw [hα] at hmem
      obtain ⟨i,rfl⟩ := hmem
      exact shrink_limit hs i)
  have hu := le_of_tendsto he.norm (Eventually.of_forall fun i => (ht i).le)
  rw [integral_const,norm_smul,norm_one,mul_one,Real.norm_of_nonneg measureReal_nonneg] at hu
  exact (not_le.mpr (half_lt_self hp)) hu

end Katznelson
end
