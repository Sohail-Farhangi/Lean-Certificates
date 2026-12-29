module
public import Covers.Spills

/-! A common tail bound for every invariant probability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

def err (n : ℕ) : ℝ≥0∞ := ∑' i, testWeight (i+n)

theorem err_lim : Tendsto err atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add
  unfold testWeight
  rw [ENNReal.tsum_geometric_two]
  norm_num

theorem dust_le (t : ℕ) : ENNReal.ofReal (dust t) ≤ testWeight t := by
  apply (ENNReal.ofReal_le_iff_le_toReal (weight_ne_top _)).mpr
  rw [dust,testWeight,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    pow_add]
  field_simp
  norm_num

theorem calm_mass (h : B.flow.InvariantLaw μ) (n : ℕ) :
    (μ:Measure D.X) (calm D n)ᶜ ≤ err n := by
  refine (measure_mono ?_).trans ((measure_iUnion_le (fun i => spill D (i+n))).trans
    (ENNReal.tsum_le_tsum fun i => (spill_mass h (i+n)).trans (dust_le _)))
  rw [calm,compl_compl]
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨hn,hx⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j-n,by rwa [Nat.sub_add_cancel hn]⟩

end Katznelson.Eleven.Tempo
end
