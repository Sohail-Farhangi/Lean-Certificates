module

public import IET.MassDisintegrate
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
public import Mathlib.Dynamics.Ergodic.Extreme

/-! # Invariant sets of positive measure have positive conditional mass

Restrict the joint law to the invariant set. The first marginal of
this restriction is an invariant measure dominated by the original
ergodic marginal, and is therefore a positive multiple of it.
Disintegration and absolute continuity finish the proof.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {η : Measure (X × Y)} [IsFiniteMeasure η] {S : X × Y → X × Y}
  {R : X → X} {E : Set (X × Y)}

theorem invariant_restriction_fst (hS : MeasurePreserving S η η)
    (hR : Ergodic R η.fst) (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hm : MeasurableSet E) (he : S ⁻¹' E =ᵐ[η] E) (hp : 0 < η E) :
    η.fst ≪ (η.restrict E).fst := by
  have hs := hS.restrict_preimage hm
  rw [Measure.restrict_congr_set he] at hs
  have h : MeasurePreserving R (η.restrict E).fst (η.restrict E).fst := by
    refine ⟨hR.measurable, ?_⟩
    unfold Measure.fst
    rw [Measure.map_map hR.measurable measurable_fst]
    have hfst : Prod.fst ∘ S =ᵐ[η.restrict E] R ∘ Prod.fst := ae_restrict_of_ae hf
    rw [← Measure.map_congr hfst, ← Measure.map_map measurable_fst hS.measurable, hs.map_eq]
  obtain ⟨c, hc⟩ := hR.eq_smul_of_absolutelyContinuous h
    (Measure.absolutelyContinuous_of_le (Measure.fst_mono Measure.restrict_le_self))
  have hn : c ≠ 0 := by
    intro hz
    have heq := congrArg (fun μ : Measure X => μ univ) hc
    simp only [Measure.fst_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      hz, zero_smul, Measure.coe_zero, Pi.zero_apply] at heq
    exact hp.ne' heq
  rw [hc]
  exact Measure.absolutelyContinuous_smul hn

variable [StandardBorelSpace Y] [Nonempty Y]

theorem conditional_positive (hS : MeasurePreserving S η η)
    (hR : Ergodic R η.fst) (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hm : MeasurableSet E) (he : S ⁻¹' E =ᵐ[η] E) (hp : 0 < η E) :
    ∀ᵐ x ∂η.fst, 0 < η.condKernel x {y | (x, y) ∈ E} := by
  let ν := η.restrict E
  apply (invariant_restriction_fst hS hR hf hm he hp).ae_le
  have hν : ν.fst ⊗ₘ ν.condKernel ≪ η.fst ⊗ₘ η.condKernel := by
    rw [ν.disintegrate _, η.disintegrate _]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hg : ∀ᵐ z ∂(ν.fst ⊗ₘ ν.condKernel), z ∈ E := by
    rw [ν.disintegrate _]
    exact ae_restrict_mem hm
  filter_upwards [hν.kernel_of_compProd, Measure.ae_ae_of_ae_compProd hg] with x hx hy
  refine lt_of_le_of_ne bot_le fun hz => ?_
  have hn : ∀ᵐ y ∂ν.condKernel x, (x, y) ∉ E := by
    rw [ae_iff]
    simp only [not_not]
    exact hx hz.symm
  obtain ⟨y, h₁, h₂⟩ := (hy.and hn).exists
  exact h₂ h₁

end IET.Mass
end
