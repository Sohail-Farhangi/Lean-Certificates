module
public import Revision.UMSmall

/-! Surjectivity of the tangent maps for finite-dimensional projections. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace
variable {E D K : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [FiniteDimensional ℝ E]
  [ProperSpace E] [TopologicalSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]

theorem project (π : K →* E) (τ : K →* D) (hp : Continuous π) (hq : Continuous τ)
    (u : E →ₗ[ℝ] D) (he : ∀ x, u (exp x) = exp (u x)) (hd : ∀ k, u (π k) = τ k)
    {v : D} (hv : v ∈ (image τ hq).tangent) :
    ∃ w ∈ (image π hp).tangent, u w = v := by
  have hln : Tendsto ln (𝓝 (1:E)) (𝓝 0) :=
    by simpa only [ln_one] using (ln_deriv (E:=E)).continuousAt.tendsto
  have hu : Tendsto u (𝓝 0) (𝓝 0) :=
    u.continuous_of_finiteDimensional.tendsto' _ _ (map_zero u)
  have hπ : Tendsto π (𝓝 1) (𝓝 1) := hp.tendsto' _ _ (map_one _)
  have h : ∀ᶠ k in 𝓝 (1:K), ln (π k) ∈ (image π hp).tangent ∧
      exp (ln (π k)) = π k ∧ ln (exp (u (ln (π k)))) = u (ln (π k)) := by
    filter_upwards [hπ.eventually (image π hp).local_log,
      hπ.eventually exp_ln,(hu.comp (hln.comp hπ)).eventually ln_exp]
      with k h1 h2 h3
    exact ⟨h1 ⟨k,rfl⟩,h2,h3⟩
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) :=
    (show Continuous (fun t : ℝ => t • v) from continuous_id.smul continuous_const).tendsto'
      _ _ (zero_smul _ _) |>.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun t : ℝ => exp (t • v)) (𝓝[≠] 0) (𝓝 1) := by
    let +nondep : NormedAlgebra ℚ D := NormedAlgebra.restrictScalars ℚ ℝ D
    simpa only [exp_zero] using ht.exp
  obtain ⟨t,⟨ht0,htl⟩,hte⟩ := (((eventually_mem_nhdsWithin).and
    (ht.eventually ln_exp)).and (ht'.eventually (small_lift τ hq (eventually_iff.mp h)))).exists
  obtain ⟨k,⟨hk,hk',hk''⟩,hτ⟩ := hte (hv t)
  have hu' : u (ln (π k)) = t • v := by
    rw [← hk'',← he,hk',hd,hτ,htl]
  refine ⟨_,(image π hp).tangent.smul_mem t⁻¹ hk,?_⟩
  rw [map_smul,hu',inv_smul_smul₀ (show t ≠ 0 from ht0)]

end Curves

end Katznelson.Expressions
end
