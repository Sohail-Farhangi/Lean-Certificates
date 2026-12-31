module

public import PMix.SeenVertical
public import PMix.SeenApproachBack
public import PMix.SeenReframe
public import PMix.WeakCarry

/-! # Recoding of the limiting pair law in planar coordinates -/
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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

variable {v : U.states ω}

variable {L : ProbabilityMeasure Graph}

theorem carried (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Prod.map (A.unwind u) (A.unwind u)) L J := by
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb' hl
  exact Weak.carry (T := rescan U ω ∘ b) hl (fun j ↦ A.reframe_preserves (b j) (k j))
    (A.unwind_meas u) (A.approach_rescan h hb) hm.fst hm.snd hj

end Admitted
end PMix.Reversal.Atlas
