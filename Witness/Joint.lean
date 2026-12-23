module
public import Witness.Prepare
public import Witness.Singular
/-! A joint existence check, before imposing the two mixing conclusions. -/
@[expose] public section
noncomputable section
namespace Witness
open Mixing MeasureTheory Tower
universe v
variable {X : Type*} [MeasurableSpace X]

def HilbertGeneration (T : Dyn X) (S : Set ℕ) : Prop :=
  ∀ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p → IsUGenerated T.koopmanRep {p}

def SingularToMixing (T : Dyn X) : Prop :=
  ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K), IsStronglyMixing W →
      ∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν

structure WeakFlip (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  equation : Equation14 T.koopmanRep (pull preserves twice) S

theorem prepare_three (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
    (∃ U : Dyn (X × ZMod 2), FlipLimit U swap S ∧ ∃ A, Avoids U S η A) ∧
    (∃ V : Dyn (X × ZMod 2), WeakFlip V swap S ∧ HilbertGeneration V S ∧
      SingularToMixing.{v} V ∧ ∃ A, Avoids V S η A) := by

  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/8 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := allocate C he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  have hp : Placed D T ε η := { h.places with
    budget := { he with total := he.total.trans (by linarith) } }
  obtain ⟨B,_,_,hw⟩ := h.realize
  refine ⟨_,hr,hp.odometer hr,
    ⟨_,flat_flip h.toSpaceRoom,(rigidPlan D T).avoids h.toSpaceRoom hη⟩,
    ⟨B.system T,⟨B.swap_preserves T,swap_twice,B.swap_commutes T,hw⟩,
      (fun _ h₁ h₂ => hw.generated h₁ h₂),?_,B.avoids h.toSpaceRoom hη⟩⟩
  intro K _ _ _ W hw'
  exact hw.singular (T := B.system T) hr.times W hw'
end Witness
