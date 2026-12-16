module
public import Katznelson.Atoms
public import Katznelson.ZeroDensity

/-! Følner's difference-set theorem, by finite Fourier transforms
and compactness followed by the preceding two estimates. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory

/-- Proposition 3.1. No correspondence or spectral theorem as an axiom. -/
theorem folner {A : Set ℤ} (hA : Positive A) :
    ∃ B : Box, ¬ Positive (B.region \ Diff A) := by
  obtain ⟨ν,hν,hv⟩ := hA.spectral
  let μ := (ν : Measure Torus)
  obtain ⟨c,hc,B,hB⟩ := atomic_lower μ hν
  refine ⟨B,zero_density _ (diffuse μ) hc ?_⟩
  rintro n ⟨hn,hn'⟩
  have hdecomp : fourier (μ.restrict (atoms μ)) n + fourier (μ.restrict (atoms μ)ᶜ) n = 0 :=
    (integral_add_compl (count_atoms μ).measurableSet (ch_integrable μ n)).trans (hv _ hn')
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hdecomp),norm_neg]
  exact hB n hn

end Katznelson
end
