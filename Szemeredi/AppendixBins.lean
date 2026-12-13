module

public import Szemeredi.AppendixPacking
public import Szemeredi.ArraySeeds
public import Szemeredi.ArraySample

/-! # Equal-mass bins and the independent-vertex model -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Szemeredi.Seeds
open scoped BigOperators ENNReal
namespace Szemeredi.Simplex

section
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype T] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_integrable {b : Ω → T} (hb : Measurable b) (g : T → ℝ) :
    Integrable (fun x => g (b x)) μ := by
  obtain ⟨M,hM⟩ := (Set.finite_range fun x => ‖g x‖).bddAbove
  exact Integrable.of_bound ((measurable_of_finite g).comp hb).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => hM ⟨b x,rfl⟩)

theorem finite_integral {b : Ω → T} (hb : Measurable b)
    (hp : ∀ t, μ.real {x | b x = t} = (Fintype.card T : ℝ)⁻¹) (g : T → ℝ) :
    (∫ x, g (b x) ∂μ) = 𝔼 x, g x := by
  classical
  let E t := {x | b x = t}
  have hm (t) : MeasurableSet (E t) := hb (measurableSet_singleton t)
  let w (t : T) := (E t).indicator fun _ => g t
  have he (x) : g (b x) = ∑ t, w t x := by
    rw [Finset.sum_eq_single_of_mem (b x) (Finset.mem_univ _)]
    · simp [w,E]
    intro t _ ht
    exact indicator_of_notMem (show x ∉ E t from Ne.symm ht) _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hm i)),
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_indicator_const _ (hm _)]
  exact congrArg (· * g t) (hp t)
end

structure Bins (n : ℕ) where
  b : unitInterval → Fin n
  meas : Measurable b
  mass : ∀ t, volume.real {x | b x = t} = (n : ℝ)⁻¹

theorem bins_exists (n : ℕ) (hn : 0 < n) : Nonempty (Bins n) := by
  have : NeZero n := ⟨hn.ne'⟩
  let μ := (n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = _ from rfl, Measure.smul_apply,smul_eq_mul,Measure.count_apply_finite _
      (Set.finite_univ),show Set.finite_univ.toFinset = (Finset.univ : Finset (Fin n)) from
        by ext; simp,Finset.card_univ,Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  obtain ⟨f,hf,hp⟩ := sample_kernel (Kernel.const Unit μ)
  have hb : Measurable (fun x => f ((),x)) := hf.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun x => f ((),x),hb,fun t => ?_⟩
  change volume.real ((fun x => f ((),x)) ⁻¹' {t}) = _
  rw [measureReal_def,← Measure.map_apply hb (measurableSet_singleton _),hp,
    Kernel.const_apply]
  simp [μ]

variable {k n : ℕ}
abbrev Cube (k : ℕ) := Fin (k+1) → unitInterval
abbrev uniforms (k : ℕ) : Measure (Cube k) :=
  Measure.pi (fun _ => (volume : Measure unitInterval))
abbrev factor (k : ℕ) := Independent.factor (fun _ : Fin (k+1) => unitInterval)

theorem uniforms_indep (k : ℕ) : iIndep (factor k) (uniforms k) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

def Bins.draw (B : Bins n) (x : Cube k) (i : Fin (k+1)) := B.b (x i)

theorem Bins.measurable_draw (B : Bins n) : Measurable (B.draw (k := k)) :=
  Measurable.of_eval fun _ => B.meas.comp (measurable_pi_apply _)

theorem Bins.integral_draw (B : Bins n) (g : (Fin (k+1) → Fin n) → ℝ) :
    (∫ x, g (B.draw x) ∂uniforms k) = 𝔼 y, g y := by
  refine finite_integral B.measurable_draw (fun y => ?_) g
  have hs : {x | B.draw x = y} =
      univ.pi (fun i => {u | B.b u = y i}) := by
    ext x
    simp [draw,funext_iff,Set.mem_pi]
  rw [measureReal_def,hs,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i, volume.real {u | B.b u = y i}) = _
  simp [B.mass]

end Szemeredi.Simplex
