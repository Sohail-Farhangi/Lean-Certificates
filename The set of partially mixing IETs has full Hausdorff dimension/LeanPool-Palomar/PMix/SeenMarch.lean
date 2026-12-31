module

public import PMix.SeenToss
public import PMix.SeenBoth

/-! # Transporting the simultaneous shift to the geometric graph pair -/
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



include A in
theorem march_preserves (j k : ℕ) (t : ℝ) :
    MeasurePreserving (march U ω t j) (seen U ω j k) (seen U ω j k) := by
  have hm := A.translate_meas t j
  have hf : Measurable (march U ω t j) := hm.prodMap hm
  have ho := A.obs_mp j k
  have ht := toss_mp (U.family.normalized ω) (delay U ω t j)
  refine ⟨hf,?_⟩
  conv_lhs => rw [← ho.map_eq,Measure.map_map hf ho.measurable,
    Measure.map_congr (A.step_observe j k t)]
  exact (ho.comp ht).map_eq

def motion (u : U.states ω) (t : ℝ) := Prod.map (A.flow u t) (A.flow u t)

theorem motion_meas (u : U.states ω) (t : ℝ) : Measurable (A.motion u t) :=
  (A.flow_meas u t).prodMap (A.flow_meas u t)

end Admitted
end PMix.Reversal.Atlas
