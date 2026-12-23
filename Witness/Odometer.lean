module
public import Witness.Select
public import Witness.Positive
public import Witness.Rank
/-! The prescribed odometer part, with the same parameterized set
of generalized-polynomial return times. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X]

/-- The limiting involution is a commuting transformation, and
rigidity holds along the doubles of the *same* S. -/
structure FlipLimit (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  strong : StrongFlip T.koopmanRep (pull preserves twice) S
  rigid : RigidDoubles T.koopmanRep S

/-- The rank two assertion is recorded by its two constituents:
a compact (two-point) skew product over a discrete-spectrum system,
and the failure of discrete spectrum of that skew product. -/
def OdometerWitness (C : Clock X) (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (c : X → ZMod 2) (hc : Measurable c),
    let T := skew coin C.R hc
    Ergodic (T.act step) T.measure ∧
    Kronecker T C.R Prod.fst ∧ ¬ DiscreteSpectrum T ∧
    FlipLimit T swap S ∧ ∃ A, Avoids T S η A

theorem Placed.odometer {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}
    (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    OdometerWitness C (along T C.P) η := by
  refine ⟨C.chi T,C.chi_meas T,h.ergodic hr,h.kronecker hr,?_,
    ⟨swap_measure C.R.measure,swap_twice,skew_swap _ _,h.strong,h.rigid⟩,h.avoids⟩
  have hm : MeasurePreserving swap (C.Q T).measure (C.Q T).measure := swap_measure C.R.measure
  have ht : StrongFlip (C.Q T).koopmanRep (pull hm swap_twice) (along T C.P) := h.strong
  refine ht.not_discrete hr.colors
    ((measurableSet_singleton (0 : ZMod 2)).preimage measurable_snd) ?_
  exact fun p => (show ∀ a : ZMod 2, 1+a=0 ↔ a ≠ 0 by decide) p.2

/-- A(1) and A(2a) together, without assumptions on the available periods. -/
theorem first_witness (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η := by
  obtain ⟨ε,he⟩ := budget_exists hη
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := C.placement he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  exact ⟨_,hr,h.odometer hr⟩

end Witness
