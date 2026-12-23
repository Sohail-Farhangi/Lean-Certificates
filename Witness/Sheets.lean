module
public import Witness.EigenSpan
public import Witness.InverseLimit

/-! The two eigenfunction factors really are the quotients by
the limiting involutions, on the nose as two-sheet maps. -/
@[expose] public section
noncomputable section
namespace Witness
open Torus MeasureTheory MeasurableSpace
variable {X Y : Type*}

theorem sheets_swap : Sheets (swap (X := X)) Prod.fst := by
  refine ⟨fun x => ⟨(x,0),rfl⟩,?_,?_⟩
  · intro x hx
    exact (show ∀ z : ZMod 2, 1 + z ≠ z by decide) _ (congrArg Prod.snd hx)
  · rintro ⟨x,e⟩ ⟨y,f⟩
    constructor
    · intro h
      exact ((show ∀ e f : ZMod 2, e = f ∨ e = 1 + f by decide) e f).imp
        (Prod.ext h) (Prod.ext h)
    · rintro (h|h) <;> have he := congrArg Prod.fst h <;> exact he

theorem sheets_torus (θ : C1 → C1) : Sheets H (quotient θ) := by
  refine ⟨fun p => ⟨choosePoint θ p,?_⟩,H_free,?_⟩
  · exact Prod.ext rfl (by simp only [choosePoint,quotient,halve_double,add_sub_cancel_right])
  · intro p q
    constructor
    · intro h
      have h₁ := congrArg Prod.fst h
      have hx : p.1 = q.1 := h₁
      have hy : (2:ℕ) • p.2 - θ p.1 = (2:ℕ) • q.2 - θ q.1 := congrArg Prod.snd h
      rw [hx] at hy
      exact (halves (sub_left_inj.mp hy)).imp (Prod.ext hx) (Prod.ext hx)
    · rintro (rfl|rfl)
      · rfl
      · exact quotient_half θ _

theorem first_discrete (a : C1) : DiscreteSpectrum (rotation m a) := by
    apply le_antisymm _ (characterSets_le _)
    intro A hA
    refine measurableSet_generateFrom ⟨phase,phase a,phase.continuous.measurable,
      phase_norm,phase_norm a,.of_forall (fun x => ?_),phase '' A,
      (phase.continuous.measurableEmbedding phase_inj).measurableSet_image' hA,?_⟩
    · rw [rotate,phase_add]
    · exact (Set.preimage_image_eq _ phase_inj).symm

end Witness
