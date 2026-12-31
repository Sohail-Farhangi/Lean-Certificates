module

public import PMix.SlideDecay

/-! # Uniqueness for all observations of labels and heights -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


variable {j : ℕ} {ν σ : Measure (P.rows A j).Points}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem weight_le (hv : (P.rows A j).Invariant ν) (hs : (P.rows A j).Invariant σ)
    (i : Fin (n+2)) : (P.rows A j).weights ν i ≤ (P.rows A j).weights σ i := by
  let ε := min 1 (D.B⁻¹*δ)
  have he : 0 < ε := lt_min zero_lt_one (mul_pos (inv_pos.mpr
    (D.stretch (P.pt 0).val.2.2).pos) A.reg.rich.pos)
  have hu : ε ≤ 1 := min_le_left _ _
  apply sub_nonpos.mp
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) he)) (Eventually.of_forall fun N ↦ ?_)
  simpa only [Finset.sum_singleton] using
    P.weight_bound A hu (min_le_right _ _) j N hv hs {i}

theorem layer_eq (hv : (P.rows A j).Invariant ν) (hs : (P.rows A j).Invariant σ)
    {E : Set (P.rows A j).Points} (hm : MeasurableSet E) (he : (P.rows A j).Layer E) :
    ν E = σ E := by
  have heq : (P.rows A j).weights ν = (P.rows A j).weights σ :=
    funext fun i ↦ le_antisymm (P.weight_le A hv hs i) (P.weight_le A hs hv i)
  have hm' : ν.real E = σ.real E := by
    rw [(P.rows A j).layer_mass hv hm he,(P.rows A j).layer_mass hs hm he,heq]
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal hm'

end Path
end PMix.Reversal.Atlas
