module

public import PMix.MarkedView

/-! # Reduction of the main theorem to the marked spectral comparison -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

open Depth

theorem Admitted.product_of_view
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) (hr : A.Finish M) :
    ProductComparison (exchange (evenOrder n) (U.family.parameter ω)) := by
  intro ρ hρ
  obtain ⟨z,t,h⟩ := choose_center A hρ
  obtain ⟨w,hw,u,b,k,π,hv⟩ := A.choose_view z.property hd
  have hc := hr hv
  have hdom := hc.le
  rw [h.old_law hw] at hdom
  have hT := exchange_preserves (evenOrder n) (U.family.normalized ω)
  have hprod := hρ.prod_ergodic hdom (h.nontrivial hw) hT
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  exact ⟨singularMass ρ,h.coupling.attains_singular (h.recovers hw hc.off_null)
    (z.magree A t) (z.persistent A t) (z.agree_attained A h.pos),
    (le_add_of_nonneg_right (Measure.zero_le _)).trans_eq (hρ.decomposition hT hprod)⟩


theorem theoremA_of_views
    (hr : ∀ {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ}
      {D : Settings U.family.A} (A : U.Admitted ω D δ),
      ∃ (ι : Type) (_count : Countable ι) (M : ι → ProbabilityMeasure ℝ),
        (∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) ∧ A.Finish M) : TheoremA := by
  apply theoremA_of_favorable
  intro n hn he U hf δ D ω hreg
  have A : U.Admitted ω D δ := ⟨hn,he,hf,hreg⟩
  obtain ⟨ι,hi,M,hd,h⟩ := hr A
  exact A.product_of_view hd h

end PMix.Reversal.Atlas
