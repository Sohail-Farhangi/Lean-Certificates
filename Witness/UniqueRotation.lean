module
public import Witness.Rotor
public import Witness.OdoErgodic
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
/-! Dense rotations have only one invariant probability measure. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {G : Type*} [NormedAddCommGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {a : G} {ν : Measure G} [IsProbabilityMeasure ν]

theorem all_translations (hd : DenseRange fun n : ℕ => n • a)
    (h : MeasurePreserving (fun x => a+x) ν ν) : ν.IsAddLeftInvariant := by
  constructor
  intro u
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (φ := fun x => u+x) (measurable_const.add measurable_id).aemeasurable
    f.continuous.aestronglyMeasurable]
  have hc : Continuous (fun y : G => ∫ x, f (y+x) ∂ν) := by
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · exact fun y => (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact fun y => .of_forall fun x => f.norm_coe_le_norm _
    · exact .of_forall fun x => f.continuous.comp (continuous_id.add continuous_const)
  refine hd.induction_on (p := fun y => (∫ x, f (y+x) ∂ν) = ∫ x, f x ∂ν) u
    (isClosed_eq hc continuous_const) ?_
  intro n
  have hh := h.iterate n
  rw [add_left_iterate] at hh
  exact MeasurePreserving.integral_comp' (f := plus (n • a)) hh f

theorem unique_rotation (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (hd : DenseRange fun n : ℕ => n • a) : UniqueLaw (rotation μ a) := by
  intro ν hν hf
  have hv : MeasurePreserving (fun x => a+x) ν ν := by
    rwa [show (fun x => a+x) = (rotation μ a).act step from funext fun x => (rotate μ a x).symm]
  have hv' := all_translations hd hv
  have h1 := Measure.addHaarMeasure_unique ν (⊤ : TopologicalSpace.PositiveCompacts G)
  have h2 := Measure.addHaarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts G)
  change ν = μ
  simp only [TopologicalSpace.PositiveCompacts.coe_top,measure_univ,one_smul] at h1 h2
  exact h1.trans h2.symm
end Witness.Torus
