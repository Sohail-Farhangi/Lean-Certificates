module
public import Katznelson.Dimension
public import NilBohr.NilSystems

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

/-- A chart downstairs bounds any Euclidean coordinate system
upstairs in a local covering. -/
theorem chart_dimension (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {X : Type} [TopologicalSpace X] {p : X → M} (hp : IsLocalHomeomorph p)
    {n : ℕ} (e : X ≃ₜ (Fin n → ℝ)) : n ≤ Module.finrank ℝ E := by
  let f := p ∘ e.symm
  have hf : IsLocalHomeomorph f := hp.comp e.symm.isLocalHomeomorph
  obtain ⟨U,hU,hu,hi⟩ := hf.isLocallyInjective 0
  let c := chartAt E (f 0)
  let b : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  apply local_dimension (f := b ∘ c ∘ f)
    (hU.inter (c.open_source.preimage hf.continuous)) ⟨0,hu,mem_chart_source _ _⟩
  · exact b.continuous.comp_continuousOn
      (c.continuousOn.comp hf.continuous.continuousOn fun _ hx => hx.2)
  intro x hx y hy he
  exact hi hx.1 hy.1 (c.injOn hx.2 hy.2 (b.injective he))

end Katznelson.Cubical
end
