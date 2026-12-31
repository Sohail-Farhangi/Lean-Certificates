module

public import PMix.PeriodHeight

/-! # A countable coordinate and an absolutely continuous marginal -/
@[expose] public section
noncomputable section
namespace PMix.Variation
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {m ν : Measure X}

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

theorem discrete_ac {f : X → Y} {g : X → Z} {σ : Measure Z} [SFinite σ]
    (hf : Measurable f) (hg : Measurable g) (hc : ν.map g ≪ σ)
    {D : Set Y} (hD : D.Countable) (hd : ∀ᵐ x ∂ν, f x ∈ D) :
    ν.map (fun x ↦ (f x,g x)) ≪ (ν.map f).prod σ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  have ht : ∀ᵐ z ∂(ν.map f).prod σ, z ∉ s := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h
  have hu := ae_of_ae_map hf.aemeasurable (Measure.ae_ae_of_ae_prod ht)
  have hv : ∀ᵐ x ∂ν, ∀ y ∈ D, (∀ᵐ z ∂σ, (y,z) ∉ s) → (y,g x) ∉ s := by
    rw [ae_ball_iff hD]
    intro y _
    by_cases hy : ∀ᵐ z ∂σ, (y,z) ∉ s
    · exact (ae_of_ae_map hg.aemeasurable (hy.filter_mono hc.ae_le)).mono
        fun _ hh _ ↦ hh
    exact Eventually.of_forall fun _ hh ↦ (hy hh).elim
  rw [Measure.map_apply (hf.prodMk hg) hs]
  change ν {x | (f x,g x) ∈ s} = 0
  have hν : ∀ᵐ x ∂ν, (f x,g x) ∉ s := by
    filter_upwards [hd,hu,hv] with x hx hy hz using hz (f x) hx hy
  simpa only [ae_iff,not_not] using hν

end PMix.Variation
