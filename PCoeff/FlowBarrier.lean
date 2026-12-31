module

public import PCoeff.FlowFar
public import PCoeff.SpotExchange

/-! # Entrance error and the one-letter time barrier in a chart -/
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


open PMix.SectionMap

variable {f : Fin k → ℝ}


def Gently (C : Channeled π) (u : ℝ) :=
  0 ≤ u ∧ u < 1 ∧ u < Room.limit k C.eps ∧
    Speed.length C.L * u < C.eps ∧
    Speed.length C.L * (1+Speed.length C.L) * u < C.eps ∧
    Room.rate k C.eps * (2*u) < C.eps

theorem realizes (X : Spot C) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) :
    X.admits (height C.row X.z ⬝ᵥ f) u := by
  obtain ⟨_,hR,_⟩ := C.room X.front X.rear
  have ht := C.small.trans_le (C.bounds X.front X.rear).2.2.1
  have hs := drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear h
  have := X.sheet.std
  exact ⟨_,realize hR X.sheet.calibrated ht X.sheet.unit
    (hs.trans hu.2.2.2.1.le) h.2⟩

theorem barrier (X : Spot C) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) :
    height C.row X.z C.label.a + C.eps ≤ height C.row X.z ⬝ᵥ f := by
  obtain ⟨_,hR,_⟩ := C.room X.front X.rear
  have hs := drift C.cut C.standard C.bent C.swept hu.1 X.front X.rear h
  have ht := missed_upper C.cut C.standard C.bent C.swept X.front X.rear hu.1 h
  exact le_of_not_gt fun he ↦
    (hR.far he (hs.trans_lt hu.2.2.2.1)).not_gt (ht.trans_lt hu.2.2.2.2.1)

end Spot
end Peak.Channeled
end PMix.Fixed
