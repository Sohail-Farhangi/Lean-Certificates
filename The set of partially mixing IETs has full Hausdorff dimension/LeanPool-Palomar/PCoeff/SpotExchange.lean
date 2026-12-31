module

public import PCoeff.SpotStep

/-! # Agreement travels both ways along a split edge -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


theorem Step.exchange (h : X.Step Y H) (t u : ℝ) :
    X.admits (boost H X.z*t) u ↔ Y.admits t u := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨den H Y.w*s,?_⟩
    have hp := h.route.pos
    have ht : 0 < den H Y.w := inv_pos.mp hp
    rw [h.route.error,inv_mul_cancel_left₀ ht.ne']
    exact hs
  rintro ⟨s,hs⟩
  exact ⟨_,(h.route.error s t).ge.trans hs⟩

theorem Step.forward (h : X.Step Y H) (he : X.admits t u) :
    Y.admits (t / boost H X.z) u := by
  rw [← h.exchange,mul_div_cancel₀ _ h.route.high.ne']
  exact he

theorem Step.backward (h : X.Step Y H) (he : Y.admits t u) :
    X.admits (boost H X.z*t) u := (h.exchange _ _).mpr he

end Spot

end Peak.Channeled

end PMix.Fixed
