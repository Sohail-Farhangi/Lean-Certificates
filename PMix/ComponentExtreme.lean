module

public import PMix.ComponentAverage

/-! # Restricting to a nontrivial invariant event breaks proportionality -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

def ErgodicLaw (T : I → X → X) (μ : Measure X) :=
  ∀ s : Set X, NullMeasurableSet s μ → (∀ i, T i ⁻¹' s =ᵐ[μ] s) →
    (∀ᵐ x ∂μ, x ∈ s) ∨ (∀ᵐ x ∂μ, x ∉ s)

theorem extreme (hm : ∀ i, MeasurePreserving (T i) μ μ)
    (he : ∀ s, MeasurableSet s →
      (∀ i, MeasurePreserving (T i) (μ.restrict s) (μ.restrict s)) →
        μ.restrict s = μ s • μ) : ErgodicLaw T μ := by
  rintro s ⟨a,ha,hsa⟩ hi
  have hs (i) : T i ⁻¹' a =ᵐ[μ] a := by
    filter_upwards [(hm i).quasiMeasurePreserving.ae hsa,hsa,hi i] with x hx hy hz
    exact hx.symm.trans (hz.trans hy)
  have hm' (i) : MeasurePreserving (T i) (μ.restrict a) (μ.restrict a) := by
    refine ⟨(hm i).measurable,?_⟩
    rw [← Measure.restrict_congr_set (hs i),← Measure.restrict_map (hm i).measurable ha,
      (hm i).map_eq,Measure.restrict_congr_set (hs i)]
  have hh := congrArg (fun m : Measure X ↦ m aᶜ) (he a ha hm')
  simp only [Measure.restrict_apply ha.compl,compl_inter_self,measure_empty,
    Measure.smul_apply,smul_eq_mul] at hh
  rcases mul_eq_zero.mp hh.symm with h|h
  · right
    filter_upwards [hsa,show ∀ᵐ x ∂μ, x ∉ a from ae_iff.mpr (by simpa using h)] with x hx hx'
    exact fun hx₀ ↦ hx' (Eq.mp hx hx₀)
  left
  filter_upwards [hsa,show ∀ᵐ x ∂μ, x ∈ a from ae_iff.mpr h] with x hx hx'
  exact Eq.mpr hx hx'

end PMix.Components
