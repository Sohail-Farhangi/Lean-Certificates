module

public import PMix.SeenMarch
public import PMix.SeenApproach
public import PMix.WeakBoth

/-! # Vertical invariance of every limiting geometric comparison -/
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

theorem invariant (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J)) :
    MeasurePreserving (A.motion u t) J J := by
  have hm := A.both hb hj
  exact Weak.both (T := translate U ω t ∘ b) (S := A.flow u t) hj
    (fun j ↦ A.march_preserves (b j) (k j) t) (A.flow_meas u t)
    (A.approach ht hbig hb) hm.fst hm.snd

end Admitted
end PMix.Reversal.Atlas
