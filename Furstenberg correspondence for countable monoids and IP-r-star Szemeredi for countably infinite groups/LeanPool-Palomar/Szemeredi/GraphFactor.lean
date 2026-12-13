module
public import Szemeredi.GraphOperator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The stationary factor of an idempotent joining -/
namespace Joining
variable {X : Type*} [m : MeasurableSpace X] {μ : ProbabilityMeasure X} (D : Joining μ μ)

def agreed (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ᵐ z ∂(D.law : Measure (X × X)), z.1 ∈ A ↔ z.2 ∈ A

@[instance_reducible] def factor : MeasurableSpace X where
  MeasurableSet' := D.agreed
  measurableSet_empty := ⟨.empty,Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,h.2.mono fun _ hz => not_congr hz⟩
  measurableSet_iUnion A h := by
    refine ⟨MeasurableSet.iUnion (fun n => (h n).1),?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (h n).2)] with z hz
    simp only [mem_iUnion]
    exact exists_congr hz

theorem factor_le : D.factor ≤ m := fun _ ha => ha.1

theorem fixed_meas (f : Hilb μ) : D.op f = f ↔ Measurable[D.factor] (f : X → ℝ) := by
  rw [D.fixed_ae]
  constructor
  · intro h A hA
    refine ⟨(Lp.stronglyMeasurable f).measurable hA,?_⟩
    filter_upwards [h] with z hz
    change f z.1 = f z.2 at hz
    exact Iff.of_eq (congrArg (· ∈ A) hz)
  · intro h
    have he (r : ℚ) : ∀ᵐ z ∂(D.law : Measure (X × X)), f z.1 < r ↔ f z.2 < r :=
      (show D.agreed (f ⁻¹' Iio (r : ℝ)) from h measurableSet_Iio).2
    filter_upwards [ae_all_iff.mpr he] with z hz
    change f z.1 = f z.2
    rcases lt_trichotomy (f z.1) (f z.2) with h'|h'|h'
    · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
      exact (h₂.not_ge ((hz q).mp h₁).le).elim
    · exact h'
    · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
      exact (h₂.not_ge ((hz q).mpr h₁).le).elim

theorem fixed_aestrong (f : Hilb μ) :
    D.op f = f ↔ AEStronglyMeasurable[D.factor] f (μ : Measure X) := by
  refine ⟨fun h => ((D.fixed_meas f).mp h).stronglyMeasurable.aestronglyMeasurable,?_⟩
  intro h
  apply (D.fixed_ae f).mpr
  have hl := D.input.quasiMeasurePreserving.ae_eq_comp h.ae_eq_mk
  have hr := D.output.quasiMeasurePreserving.ae_eq_comp h.ae_eq_mk
  refine hl.trans (EventuallyEq.trans ?_ hr.symm)
  have he (r : ℚ) : ∀ᵐ z ∂(D.law : Measure (X × X)), h.mk f z.1 < r ↔ h.mk f z.2 < r :=
    (show D.agreed (h.mk f ⁻¹' Iio (r : ℝ)) from h.stronglyMeasurable_mk.measurable
      measurableSet_Iio).2
  filter_upwards [ae_all_iff.mpr he] with z hz
  change h.mk f z.1 = h.mk f z.2
  apply le_antisymm
  · by_contra! h'
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
    exact h₂.not_ge ((hz q).mpr h₁).le
  · by_contra! h'
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
    exact h₂.not_ge ((hz q).mp h₁).le

theorem pair_fixed (f g : Hilb μ) (hg : D.op g = g) :
    ⟪D.op f,g⟫ = ⟪f,g⟫ := by
  rw [real_inner_comm,D.pairing,(D.fixed g).mp hg,LinearIsometry.inner_map_map,real_inner_comm]

/-- An idempotent joining operator is exactly conditional expectation
onto the sigma field of events that agree at its two ends. -/
theorem op_eq_Q (hi : ∀ f, D.op (D.op f) = D.op f) :
    D.op = Q D.factor_le := by
  apply ContinuousLinearMap.ext
  intro f
  have h : D.op (D.op f - Q D.factor_le f) = D.op f - Q D.factor_le f := by
    rw [map_sub,hi,(D.fixed_aestrong _).mpr (Q_base _ _)]
  have h' := D.pair_fixed f _ h
  have h'' : ⟪Q D.factor_le f,D.op f - Q D.factor_le f⟫ = ⟪f,D.op f - Q D.factor_le f⟫ :=
    inner_condExpL2_eq_inner_fun (𝕜 := ℝ) D.factor_le f _ ((D.fixed_aestrong _).mp h)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,h',h'',sub_self]

end Joining
end Szemeredi.Graph
