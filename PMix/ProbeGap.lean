module

public import PMix.ProbePath

/-! # A quantitative implication for all events, without a layer restriction -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


variable {ν : P.Law A} {b e : ℝ}

theorem strong_gap (hb : 0 < b) (he : 0 < e)
    (h : P.Transport A ν) (hj : A.Joining (P.pt 0) (ν 0))
    (ha : ∀ j, P.IsolatedAt A j (ν j) b e)
    {E : Set (P.rows A 0).Points} (hm : MeasurableSet E)
    {t : ℝ} (ht : 0 ≤ t) (hw : 2*e < (P.rows A 0).area.real ((P.rows A 0).fault E t)) :
    b/2 < (ν 0).real ((P.rows A 0).clash E) := by
  let C := P.rows A 0
  have : IsProbabilityMeasure C.area := A.probability _
  have : IsProbabilityMeasure (ν 0) := hj.prob
  obtain ⟨V,hV,hf⟩ := P.obs_near A hm (show 0 < min b e / 8 by positivity)
  obtain ⟨j,h₁,h₂⟩ := hf.exists
  let F := P.observation A j ⁻¹' V
  have hF : MeasurableSet F := hV.preimage (P.obs_meas A j)
  have hi : MeasurePreserving id C.area C.area := MeasurePreserving.id _
  have ha' : C.area.real (C.fault E t) ≤ C.area.real (C.fault F t) +
      2*(C.area.real (E \ F) + C.area.real (F \ E)) := compare_clash hi (C.v_area t) hm hF
  have hf' : e < C.area.real (C.fault F t) := by
    linarith only [ha',hw,h₁,h₂,min_le_right b e,he]
  have hg := P.pulled_gap A h ha j hF (P.obs_layer A j V) ht hf'
  have h₃ : MeasurePreserving Prod.fst (ν 0) C.area := ⟨measurable_fst,hj.first⟩
  have h₄ : MeasurePreserving Prod.snd (ν 0) C.area := ⟨measurable_snd,hj.second⟩
  have hk : (ν 0).real (C.clash F) ≤ (ν 0).real (C.clash E) +
      2*(C.area.real (F \ E) + C.area.real (E \ F)) := compare_clash h₃ h₄ hF hm
  linarith only [hk,hg,h₁,h₂,min_le_left b e]

end Path
end PMix.Reversal.Atlas
