module
public import Witness.Mixing
/-! Three witnesses and the positive theorem for one and the same
set. The independent period demands of the analytic construction may
still be imposed. -/
@[expose] public section
noncomputable section
namespace Witness
open Mixing MeasureTheory Tower
universe v
variable {X : Type*} [MeasurableSpace X]

def RigidWitness (X : Type*) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ U : Dyn (X × ZMod 2), WeaklyMixing U ∧ FlipLimit U swap S ∧ ∃ A, Avoids U S η A

def MildWitness (X : Type*) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ V : Dyn (X × ZMod 2), MildlyMixing V ∧ WeakFlip V swap S ∧ HilbertGeneration V S ∧
    SingularToMixing.{v} V ∧ ∃ A, Avoids V S η A

theorem Tower.Ready.two {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}
    (h : Ready C T ε η) (hη : 0 < η) (hr : Recurring (along T C.P)) :
    RigidWitness X (along T C.P) η ∧ MildWitness.{v,_} X (along T C.P) η := by
  obtain ⟨B,hi,_,hw⟩ := h.realize
  refine ⟨⟨_,h.weak hr,flat_flip h.toSpaceRoom,(rigidPlan C T).avoids h.toSpaceRoom hη⟩,
    ⟨B.system T,hi.mild h hr hw,⟨B.swap_preserves T,swap_twice,B.swap_commutes T,hw⟩,
      (fun _ h₁ h₂ => hw.generated h₁ h₂),?_,B.avoids h.toSpaceRoom hη⟩⟩
  intro K _ _ _ W hw'
  exact hw.singular (T := B.system T) hr.times W hw'

theorem three (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
      RigidWitness X S η ∧ MildWitness.{v,_} X S η := by
  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/8 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := allocate C he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  have hp : Placed D T ε η := { h.places with
    budget := { he with total := he.total.trans (by linarith) } }
  exact ⟨_,hr,hp.odometer hr,h.two hη hr⟩
end Witness
