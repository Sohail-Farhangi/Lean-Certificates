module
public import Revision.ULifting
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Real isometric actions and the faithful strongly continuous regular action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

structure Action (K E : Type) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  A : K → E →ₗᵢ[ℝ] E
  one : ∀ v, A 1 v = v
  mul : ∀ g h v, A (g*h) v = A g (A h v)
  cont : ∀ v, Continuous (fun g => A g v)

variable {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

def regular : Action K (Lp ℝ 2 μ) where
  A k := Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_mul_left μ k⁻¹)
  one v := by
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (1:K)⁻¹) v = v
    have he : (fun x : K => (1:K)⁻¹ * x) = id := by ext; simp
    simpa only [he] using! Lp.compMeasurePreserving_id_apply v
  mul g h v := by
    have he : (fun x : K => (g*h)⁻¹*x) =
        (fun y => h⁻¹*y) ∘ (fun x => g⁻¹*x) := by ext; simp [mul_assoc]
    change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (g*h)⁻¹) v = _
    simpa only [he] using! Lp.compMeasurePreserving_comp_apply v
      (measurePreserving_mul_left μ h⁻¹) (measurePreserving_mul_left μ g⁻¹)
  cont v := by
    let F (k : K) : C(K,K) := ⟨fun x => k⁻¹*x,continuous_const.mul continuous_id⟩
    have hf : Continuous F := (⟨fun z => z.1⁻¹*z.2,
      continuous_fst.inv.mul continuous_snd⟩ : C(K × K,K)).curry.continuous
    exact (continuous_const (y:=v)).compMeasurePreservingLp hf
      (fun k => measurePreserving_mul_left μ k⁻¹) (by norm_num)

theorem faithful [μ.IsOpenPosMeasure] {x : K} (hx : x ≠ 1) :
    ∃ v, (regular μ).A x v ≠ v := by
  let f (k : K) := dist k 1
  have hf : Continuous f := continuous_id.dist continuous_const
  have hl : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := hl.toLp f
  refine ⟨v,fun h => ?_⟩
  have hp := measurePreserving_mul_left μ x⁻¹
  have he := Lp.coeFn_compMeasurePreserving v hp
  change Lp.compMeasurePreserving _ hp v = v at h
  rw [h] at he
  have hi : f =ᵐ[μ] (f ∘ (fun k => x⁻¹*k)) :=
    hl.coeFn_toLp.symm.trans (he.trans (hl.coeFn_toLp.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae))
  have h' := (hf.ae_eq_iff_eq μ (hf.comp (continuous_const.mul continuous_id))).mp hi
  exact hx (by simpa [f] using congrFun h' x)


end Spectral

end Katznelson.Lifting
end
