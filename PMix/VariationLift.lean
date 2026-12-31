module

public import PMix.VariationExceptional

/-! # Transfer of uniform bounds by a local intertwiner -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

variable [IsFiniteMeasure ν]

theorem stable_lift {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y]
    {j : X → Y} (hj : MeasurableEmbedding j)
    {f : ℝ → X → X} {g : ℝ → Y → Y} (hf : ∀ t, Measurable (f t))
    (hg : ∀ t, Measurable (g t)) (hs : Stable (ν.map j) g)
    (he : ∀ᵐ x ∂ν, ∀ᶠ t in 𝓝 (0:ℝ), j (f t x) = g t (j x)) :
    Stable ν f := by
  let E (t : ℝ) := {x | j (f t x) = g t (j x)}ᶜ
  have hm (t : ℝ) : MeasurableSet (E t) :=
    (measurableSet_eq_fun (hj.measurable.comp (hf t)) ((hg t).comp hj.measurable)).compl
  have ht := vanishing (ν := ν) (L := 𝓝 (0:ℝ)) hm (by
    filter_upwards [he] with x hx using hx.mono fun t h ↦ not_not.mpr h)
  intro ε hε
  have he' := ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [he',hs _ (half_pos hε)] with t ht' hs' s hm'
  have hj' := hj.measurableSet_image.mpr hm'
  specialize hs' _ hj'
  have hh := compare (ν := ν) (s := f t ⁻¹' s)
    (t := j ⁻¹' (g t ⁻¹' (j '' s))) (u := E t) (by
      intro x hx
      have hji : j (f t x) = g t (j x) := not_not.mp hx
      change f t x ∈ s ↔ g t (j x) ∈ j '' s
      rw [← hji,hj.injective.mem_set_image])
  rw [measureReal_def,measureReal_def,Measure.map_apply hj.measurable
    (hj'.preimage (hg t)),Measure.map_apply hj.measurable hj',
    hj.injective.preimage_image] at hs'
  change |ν.real (j ⁻¹' (g t ⁻¹' (j '' s))) - ν.real s| < ε/2 at hs'
  change ν.real (E t) < ε/2 at ht'
  rw [abs_lt] at hs' ⊢
  rw [abs_le] at hh
  constructor <;> linarith

end PMix.Variation
