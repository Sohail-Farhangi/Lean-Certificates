module

public import IET.Hilbert
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Koopman operators, equality modulo null sets, and factors -/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace IET

noncomputable section

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ω : Measure Z}

abbrev pull {f : X → Y} (hf : MeasurePreserving f μ ν) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ f hf

theorem pull_ae {f f' : X → Y} (hf : MeasurePreserving f μ ν)
    (hf' : MeasurePreserving f' μ ν) (h : f =ᵐ[μ] f') (g : Lp ℂ 2 ν) :
    pull hf g = pull hf' g := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving g hf).trans
    ((h.fun_comp g).trans (Lp.coeFn_compMeasurePreserving g hf').symm)

theorem pull_comp {f : X → Y} {g : Y → Z} (hf : MeasurePreserving f μ ν)
    (hg : MeasurePreserving g ν ω) (v : Lp ℂ 2 ω) :
    pull (hg.comp hf) v = pull hf (pull hg v) :=
  Lp.compMeasurePreserving_comp_apply v hg hf

theorem pull_surjective {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : Measurable R) (hi : R ∘ T =ᵐ[μ] id) :
    Function.Surjective (pull hT) := by
  have hr : MeasurePreserving R μ μ := by
    refine ⟨hR, ?_⟩
    calc
      μ.map R = (μ.map T).map R := by rw [hT.map_eq]
      _ = μ := by rw [Measure.map_map hR hT.measurable, Measure.map_congr hi, Measure.map_id]
  intro f
  refine ⟨pull hr f, ?_⟩
  rw [← pull_comp, pull_ae _ (MeasurePreserving.id μ) hi]
  exact Lp.compMeasurePreserving_id_apply _

variable {T : X → X} {S : Y → Y} {π : Y → X}

theorem pull_pow (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π ν μ) (hc : π ∘ S =ᵐ[ν] T ∘ π)
    (n : ℕ) (f : Lp ℂ 2 μ) :
    (pull hS ^ n) (pull hπ f) = pull hπ ((pull hT ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change pull hS ((pull hS ^ n) (pull hπ f)) = pull hπ (pull hT ((pull hT ^ n) f))
    rw [ih, ← pull_comp, ← pull_comp]
    exact pull_ae _ _ hc _

theorem factor_correlations (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π ν μ) (hc : π ∘ S =ᵐ[ν] T ∘ π)
    (n : ℕ) (f g : Lp ℂ 2 μ) :
    ⟪pull hπ g, (pull hS ^ n) (pull hπ f)⟫_ℂ = ⟪g, (pull hT ^ n) f⟫_ℂ := by
  rw [pull_pow hT hS hπ hc, LinearIsometry.inner_map_map]

theorem NoDecay.factor (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π ν μ) (hc : π ∘ S =ᵐ[ν] T ∘ π)
    (hd : NoDecay (pull hS)) : NoDecay (pull hT) := by
  intro f hf
  apply (pull hπ).injective
  rw [map_zero]
  apply hd
  simpa only [factor_correlations hT hS hπ hc] using hf

end

end IET
