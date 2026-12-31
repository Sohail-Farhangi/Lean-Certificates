module

public import PMix.ProbeApprox
public import PMix.ProbeCompare
public import PMix.ProbeLate

/-! # Uniform late displacement on every limiting chart for every horizontal layer -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem limit_motion {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ (u : U.states ω) (E : Set (A.Frame u).Points), MeasurableSet E →
      (A.Frame u).Layer E → ∀ s : ℝ, 0 ≤ s →
      e < (A.Frame u).area.real ((A.Frame u).fault E s) →
      ∀ᶠ t : ℝ in atTop, 2*d < (A.Frame u).area.real ((A.Frame u).fault E t) := by
  let ε := Real.sqrt (e/2) / 4
  have he' : 0 < ε := by unfold ε; positivity
  have heq : (4*ε)^2 = e/2 := by
    rw [show 4*ε = Real.sqrt (e/2) by unfold ε; ring,Real.sq_sqrt (by positivity)]
  obtain ⟨d,hd,h⟩ := A.token_motion he'
  refine ⟨d/4,by positivity,?_⟩
  intro u E hm hl s hs hw
  let C := A.Frame u
  have : IsProbabilityMeasure C.area := A.probability u
  obtain ⟨S,hS,hf,h₁,h₂⟩ := C.approx_token hl hm
    (show 0 < min e d / 8 by positivity)
  let F := C.token ⁻¹' S
  have hF : MeasurableSet F := hS.preimage C.mtoken
  have hi : MeasurePreserving id C.area C.area := MeasurePreserving.id _
  have hv : (4*ε)^2 < C.area.real (C.fault F s) := by
    have ha : C.area.real (C.fault E s) ≤ C.area.real (C.fault F s) +
        2*(C.area.real (E \ F) + C.area.real (F \ E)) := compare_clash hi (C.v_area s) hm hF
    rw [heq]
    linarith only [ha,hw,h₁,h₂,min_le_left e d]
  filter_upwards [h u S hS hf s hs hv] with t ht
  have hb : C.area.real (C.fault F t) ≤ C.area.real (C.fault E t) +
      2*(C.area.real (F \ E) + C.area.real (E \ F)) := compare_clash hi (C.v_area t) hF hm
  linarith only [ht,hb,h₁,h₂,min_le_right e d]

end Admitted
end PMix.Reversal.Atlas
