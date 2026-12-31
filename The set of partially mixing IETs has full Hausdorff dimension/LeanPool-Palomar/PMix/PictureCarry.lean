module

public import PMix.PictureExact
public import PMix.WeakRetain

/-! # Transport of the joint law through one return -/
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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

theorem retained_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ recordLaw U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (Prod.map (A.unwind u) (A.unwind u)) (id : Plane → Plane))
      (L : Measure Picture) (J : Measure Picture) := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb'
    (A.picture_limit (b := fun j ↦ b j+1) hl)
  refine Weak.retained (T := reframe U ω ∘ b) hl (fun j ↦ A.reframe_record _ (k j))
    ((A.unwind_meas u).prodMap (A.unwind_meas u)) ?_ hj
  have hf := A.approach_rescan h hb
  filter_upwards [hm.fst.quasiMeasurePreserving.ae hf,hm.snd.quasiMeasurePreserving.ae hf]
    with p hp hq
  exact Weak.Approaches.pair (p := p) hp hq

end Admitted
end PMix.Reversal.Atlas
