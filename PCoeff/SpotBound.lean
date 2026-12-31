module

public import PCoeff.SpotLocalize
public import PCoeff.FabricMatches

/-! # Bounding every aligned event by a global failure of detection -/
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


open Tape

theorem admits_of_mass (X : Spot C) (hf : X.free) (ht : 0 < t)
    (hm : 1-u ≤ X.sheet.law.real (X.sheet.aligned t)) : X.admits t u := by
  have := X.sheet.std
  obtain ⟨s,hs⟩ := X.sheet.match_move hf ht.le
  have h := hm.trans (measureReal_mono hs)
  rw [measureReal_compl (Defect.measurable X.sheet.axes _ _),X.sheet.unit] at h
  exact ⟨s,by unfold Defect.error; linarith only [h]⟩

end Spot

open Tape

theorem bound_aligned (C : Channeled π) (ξ : Tape.Path (Gaps C.row C.L C.R))
    (hf : ∀ i, (C.spot ξ i).free) (hl : u < Room.fine k C.eps)
    (hn : ∀ i, ¬ (window C.cut C.standard (test C.row C.L C.R) u).hit ξ i)
    (i : ℤ) (ht : 0 < t) : (C.spot ξ i).sheet.law.real
        ((C.spot ξ i).sheet.aligned t) < 1-u := by
  by_contra! he
  obtain ⟨j,hj⟩ := C.localize ξ hf hl i ht ((C.spot ξ i).admits_of_mass (hf i) ht he)
  exact hn j hj

end Peak.Channeled

end PMix.Fixed
