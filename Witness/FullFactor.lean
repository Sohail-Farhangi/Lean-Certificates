module
public import Witness.TorusCharacters
/-! Full Kronecker factor of the analytic skew rotation. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {a b : C1} {g : C(C1,ℝ)} {θ : C1 → C1} {S : Set ℕ}

theorem full_factor (hm : Measurable θ)
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x))
    (hf : FlipLimit (rotor a b g) H S) (hr : Recurring S) :
    Kronecker (rotor a b g) (bottom a b) (quotient θ) ∧ ¬ DiscreteSpectrum (rotor a b g) := by
  obtain ⟨A,hA,ha⟩ := sheet hm
  refine ⟨⟨quotient_measure hm,intertwine he (measurePreserving_fst (ν := m)),
    bottom_discrete _ _,?_⟩,hf.strong.not_discrete hr.colors hA ha⟩
  intro f h
  have hj := hf.strong.fixed hr.colors h
  have hp := pull_ae hf.preserves hf.twice f
  rw [hj] at hp
  exact ⟨⇑f ∘ choosePoint θ, (Lp.stronglyMeasurable f).measurable.comp (choosePoint_meas hm),
    H_factors θ hp.symm⟩
end Witness.Torus
