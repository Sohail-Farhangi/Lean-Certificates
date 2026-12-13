module
public import Szemeredi.GraphTransport
public import Szemeredi.GraphLayers
public import Szemeredi.ArrayInnovation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Local projections after adjoining independent randomness -/

open Seeds MeasurableSpace

variable {Ω U Z : Type} {a r p : MeasurableSpace Ω} [m : MeasurableSpace Ω] [n : MeasurableSpace U] [m' : MeasurableSpace Z]
  {μ : Measure Ω} {ν : Measure U} {π : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

omit m m' in
theorem bit_pull {f : Z → Ω} (A : Set Ω) : bit (f ⁻¹' A) = bit A ∘ f := by
  ext z
  by_cases h : f z ∈ A <;> simp [bit,h]

theorem lift_relative {f : Z → Ω} (hf : MeasurePreserving f π μ)
    (h : RelativeTo μ a r p) (ha : a ≤ m) (hr : r ≤ m) (hp : p ≤ m) :
    RelativeTo π (a.comap f) (r.comap f) (p.comap f) := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := measurableSet_comap.mp hB
  change π[bit (f ⁻¹' A) | _] =ᵐ[π] π[bit (f ⁻¹' A) | _]
  rw [bit_pull]
  have h' : Measurable (bit A) := measurable_const.indicator (ha _ hA)
  have hi := integrable_bit (μ := μ) (ha _ hA)
  refine (pull_ce hf hr hi h').trans (EventuallyEq.trans ?_ (pull_ce hf hp hi h').symm)
  exact hf.quasiMeasurePreserving.ae (h A hA)

omit m n in
theorem paired_mono {a b : MeasurableSpace Ω} (v : MeasurableSpace U) (h : a ≤ b) :
    a.prod v ≤ b.prod v := sup_le_sup (comap_mono h) le_rfl

omit m n in
theorem fst_meas (a : MeasurableSpace Ω) (v : MeasurableSpace U) :
    Measurable[a.prod v,a] Prod.fst := Measurable.of_comap_le le_sup_left

omit m n in
theorem section_meas (a : MeasurableSpace Ω) (v : MeasurableSpace U) (u : U) :
    Measurable[a,a.prod v] (fun z => (z,u)) := by
  let : MeasurableSpace Ω := a
  let : MeasurableSpace U := v
  exact measurable_prodMk_right

theorem add_noise (h : RelativeTo μ a r p)
    (ha : a ≤ m) (hr : r ≤ m) (hp : p ≤ a) (hp' : p ≤ r) :
    RelativeTo (μ.prod ν) (a.prod n) (r.comap Prod.fst) (p.comap Prod.fst) := by
  have ha' : a.prod n ≤ (inferInstance : MeasurableSpace (Ω × U)) := paired_mono n ha
  have hr' : r.comap (Prod.fst : Ω × U → Ω) ≤ (inferInstance : MeasurableSpace (Ω × U)) :=
    (comap_mono hr).trans le_sup_left
  refine RelativeTo.symm (relative_of_centered hr' ha'
    ((comap_mono hp).trans le_sup_left) ?_) hr' ha' (comap_mono hp')
  intro B hB A hA
  obtain ⟨C,hC,rfl⟩ := measurableSet_comap.mp hB
  have hi := integrable_bit (μ := μ) (hr _ hC)
  have hc : Measurable (bit C) := measurable_const.indicator (hr _ hC)
  have he : residual (μ.prod ν) (p.comap Prod.fst) (Prod.fst ⁻¹' C) =ᵐ[μ.prod ν]
      (fun z => residual μ p C z.1) := by
    unfold Seeds.residual
    rw [bit_pull]
    exact EventuallyEq.rfl.sub (pull_ce measurePreserving_fst (hp.trans ha) hi hc)
  rw [setIntegral_congr_ae (ha' _ hA) (he.mono fun _ hx _ => hx)]
  have hi' : Integrable (fun z : Ω × U => residual μ p C z.1) (μ.prod ν) :=
    (integrable_residual (hr _ hC)).comp_fst ν
  rw [← integral_indicator (ha' _ hA),integral_prod_symm _ (hi'.indicator (ha' _ hA))]
  refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  let D := (fun x => (x,u)) ⁻¹' A
  have hd : MeasurableSet[a] D := section_meas a n u hA
  change (∫ x, D.indicator (residual μ p C) x ∂μ) = 0
  rw [integral_indicator (ha _ hd),setIntegral_residual_comm (hp.trans ha) (hr _ hC) (ha _ hd)]
  exact h.setIntegral_residual ha hr hd hC

theorem shared_noise (h : RelativeTo μ a r p)
    (ha : a ≤ m) (hr : r ≤ m) (hp : p ≤ a) (hp' : p ≤ r) :
    RelativeTo (μ.prod ν) (a.prod n) (r.prod n) (p.prod n) :=
  (add_noise h ha hr hp hp').expose (paired_mono _ ha)
    ((comap_mono hr).trans le_sup_left) ((comap_mono hp).trans le_sup_left)
    ((comap_mono hp').trans le_sup_left) le_sup_right

end Szemeredi.Graph
