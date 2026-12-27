module
public import Szemeredi.ArrayOrderIso

/-! # Local residual sampling at every support of a finite diagram -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Lift

open Seeds

variable {J X Y Ω : Type} [PartialOrder J] [MeasurableSpace X] [MeasurableSpace Y]

variable {n : ℕ} (e : Fin n ≃ J)

def applyRule (f : Seeds.Diagram.Rule (earlier e) X Y) (y₀ : Y)
    (z : Cell J X × (Fin n → unitInterval)) : Cell J Y :=
  (Seeds.Diagram.run f y₀ n (reorder e z.1) z.2).1 ∘ e.symm

theorem rule_local {f : Seeds.Diagram.Rule (earlier e) X Y}
    (hf : ∀ i, Measurable (f i)) (y₀ : Y) : LocalGrid id (applyRule e f y₀) := by
  intro j
  let C := {i : Fin n | e i ≤ j}
  let _ := field X (Iic j)
  have hc : ∀ i ∈ C, earlier e i ⊆ C := by
    intro i hi r hr
    exact (show e r < e i from hr).le.trans hi
  have hz : ∀ i ∈ C, Measurable (fun z : Cell J X × (Fin n → unitInterval) => reorder e z.1 i) := by
    intro i hi
    have hm : Measurable (fun z : Cell J X => z (e i)) :=
      measurable_iff_comap_le.mpr (le_localField (coordinate X) (show e i ∈ Iic j from hi))
    exact hm.comp measurable_fst
  exact Seeds.Diagram.run_local hf y₀ hc (u := Prod.snd) (z := fun w => reorder e w.1) hz
    (fun i _ => (measurable_pi_apply i).comp measurable_snd) n (e.symm j) (by simp [C])

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Cell J X} {b : Ω → Cell J Y}

def recover (z : Seeds.Diagram.State n X Y) : Cell J X × Cell J Y :=
  (z.2 ∘ e.symm,z.1 ∘ e.symm)

omit [PartialOrder J] in
theorem recover_meas : Measurable (recover (X := X) (Y := Y) e) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst)

theorem Conditional.sample_in_order [StandardBorelSpace Y] [Nonempty Y]
    (h : Conditional μ a b) (he : Monotone e.symm) :
    ∃ r : Cell J X × (Fin n → unitInterval) → Cell J Y, LocalGrid id r ∧
      marked (μ.map a) (Seeds.Diagram.uniforms n) r = μ.map (fun w => (a w,b w)) := by
  let y₀ := Classical.arbitrary Y
  obtain ⟨f,hf,hs⟩ := (h.ordered e he).sample_product y₀
  refine ⟨applyRule e f y₀,rule_local e hf y₀,?_⟩
  have hr : MeasurePreserving (reorder e) (μ.map a) (μ.map (reorder e ∘ a)) :=
    ⟨measurable_reorder e,Measure.map_map (measurable_reorder e) h.ma⟩
  have ht := hs.comp (hr.prod (MeasurePreserving.id _))
  have hh := congrArg (fun ν => Measure.map (recover (X := X) (Y := Y) e) ν) ht.map_eq
  rw [Measure.map_map (recover_meas e) ht.measurable,Measure.map_map (recover_meas e)
    (((measurable_reorder e).comp h.mb).prodMk ((measurable_reorder e).comp h.ma))] at hh
  simpa only [marked,recover,Prod.map,Function.comp_def,id_eq,Seeds.Diagram.run_data,reorder,
    e.apply_symm_apply,applyRule] using hh

variable [Fintype J]

abbrev Draws (J : Type) [Fintype J] := Fin (Fintype.card J) → unitInterval

abbrev draws (J : Type) [Fintype J] : Measure (Draws J) := Seeds.Diagram.uniforms _

theorem Conditional.sample [StandardBorelSpace Y] [Nonempty Y] (h : Conditional μ a b) :
    ∃ r : Cell J X × Draws J → Cell J Y, LocalGrid id r ∧
      marked (μ.map a) (draws J) r = μ.map (fun w => (a w,b w)) := by
  obtain ⟨e,he⟩ := ordered_index J
  exact h.sample_in_order e he

end Szemeredi.Graph.Lift
