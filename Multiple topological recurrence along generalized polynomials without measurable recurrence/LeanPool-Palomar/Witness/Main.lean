module
public import Witness.AnalyticWitness
public import Witness.AllocateAll
public import Witness.Three
/-! One prescribed odometer, one set of positive integers, all four witnesses. -/
@[expose] public section
noncomputable section
namespace Witness
open Tower Torus
universe v
variable {X : Type*} [MeasurableSpace X]

theorem theoremA (C : Clock X) {η : ℝ} (hη : 0 < η) (hu : η < 1/2) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
      AnalyticWitness S η ∧ RigidWitness X S η ∧ MildWitness.{v,_} X S η := by
  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/100 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  let W : Words T ε := fun j => Classical.choice (encode (T j) (he.positive j) (he.positive j))
  obtain ⟨a,b,h⟩ := resonate C.grows W he.positive
  have he' : Budget ε (η/8) := { he with total := he.total.trans (by linarith) }
  obtain ⟨u,hu',hs,⟨D⟩⟩ := allocate_all C he' ht h
  let L := C.select u hu'
  have hr := hT L.P L.positive L.grows
  have ho : Placed L T ε η := { hs.places with
    budget := { he with total := he.total.trans (by linarith) } }
  exact ⟨_,hr,ho.odometer hr,D.analytic_witness he hη hu ht L.positive h.dense hr,
    hs.two hη hr⟩
end Witness
