module

public import Sharp.Circle
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Probability measures on the circle are determined, topologically, by their Fourier coefficients -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology

namespace Sharp

def intCLM (μ : ProbabilityMeasure Torus) : C(Torus,ℂ) →L[ℂ] ℂ := by
  have hi (f : C(Torus,ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(Torus,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun a f => integral_const_mul a _ }
  refine L.mkContinuous 1 ?_
  intro f
  change ‖∫ x, f x ∂μ‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (ae_of_all _ (fun x => f.norm_coe_le_norm x))

def allHat (μ : ProbabilityMeasure Torus) := hat μ.toMeasure

theorem allHat_injective : Function.Injective allHat := by
  intro μ ν h
  have hd : Dense (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(Torus,ℂ)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure :
      Set C(Torus,ℂ)) = _
    rw [span_fourier_closure_eq_top]
    rfl
  have he : intCLM μ = intCLM ν := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨k,rfl⟩
    have hh := congrFun h (-k)
    simp only [allHat,hat,neg_neg] at hh
    exact hh
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Torus,ℂ) := ⟨fun x => f x, by fun_prop⟩
  have hh := DFunLike.congr_fun he g
  change (∫ x, (f x:ℂ) ∂μ) = ∫ x, (f x:ℂ) ∂ν at hh
  simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hh

theorem allHat_cont : Continuous allHat := by
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) (BoundedContinuousFunction.mkOfCompact (fourier (-k)))

theorem weak_limit {P : ℕ → ProbabilityMeasure Torus} {F : ℤ → ℂ}
    (h : ∀ k, Tendsto (fun j => hat (P j) k) atTop (𝓝 (F k))) :
    ∃ μ : ProbabilityMeasure Torus, Tendsto P atTop (𝓝 μ) ∧ allHat μ = F := by
  have he := allHat_cont.isClosedEmbedding allHat_injective
  have ht : Tendsto (allHat ∘ P) atTop (𝓝 F) := tendsto_pi_nhds.mpr h
  obtain ⟨μ,hμ⟩ := he.isClosed_range.mem_of_tendsto ht (Eventually.of_forall
    (fun i => ⟨P i,rfl⟩))
  exact ⟨μ,he.isEmbedding.tendsto_nhds_iff.mpr (by rwa [hμ]),hμ⟩

end Sharp
