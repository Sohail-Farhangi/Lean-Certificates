module
public import IET.Saturation
public import IET.Compress
public import IET.Statement

/-! # Reduction of the signed theorem to a single live vector on the unit interval -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace IET
open Compress
noncomputable section
universe u

theorem Live.ne_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {ht : MeasurePreserving T μ μ} {f : Lp ℂ 2 μ} (hl : Live ht f) : f ≠ 0 := by
  rintro rfl
  have hzero (i : ℕ) := (ht.iterate i).quasiMeasurePreserving.ae (Lp.coeFn_zero ℂ 2 μ)
  obtain ⟨x, ⟨i, hi⟩, hx⟩ := (hl.seen.and (ae_all_iff.mpr hzero)).exists
  exact hi (hx i)

def LiveExample : Prop :=
  ∃ (T : ℝ → ℝ) (h : IntervalModel 0 1 uniform T), Ordinary 0 1 T ∧
    ∃ f : Lp ℂ 2 uniform, Live h.preserves f

theorem statementA_iff_noLive : StatementA.{u} ↔ ¬ LiveExample := by
  rw [statementA_iff_ordinary]
  constructor
  · rintro h ⟨T, ht, ho, f, hl⟩
    have := uniform_prob
    exact hl.ne_zero (h ht ho f hl.decay)
  intro h a b μ T hm ho f hf
  by_contra hne
  have := hm.prob
  obtain ⟨ν, hac, hp, ht, g, hg⟩ := live_restrict hm.preserves f hne hf
  have hν : ∀ᵐ z ∂ν, z ∈ Ioo a b := hac.ae_le (Cover.mem hm)
  have h₀ : NullSingletonClass μ := by
    obtain ⟨c, rfl⟩ := hm.length
    constructor
    intro x
    simp only [Measure.smul_apply, measure_singleton, smul_zero]
  have h₁ : NullSingletonClass ν := ⟨fun x => hac (measure_singleton x)⟩
  have he := exchange_model hm hν ht hac
  exact h ⟨exchange a b ν T, he, exchange_ordinary hm hν ht ho, _,
    hg.lift he.preserves (quant_pres hm.lt hν) (quant_factor hm hν ht)⟩

end
end IET
