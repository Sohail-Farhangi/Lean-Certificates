module
public import Witness.Plan
/-! The invariant full-measure interior of the towers. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

def core (m j : ℕ) : Set X := {x | m ≤ B.level j x ∧ B.level j x + m + 1 < C.P j}

theorem core_meas (m j : ℕ) : MeasurableSet (B.core m j) :=
  (B.meas j) (Set.to_countable {a | m ≤ a ∧ a + m + 1 < C.P j}).measurableSet

theorem core_mass (m j : ℕ) :
    1 - (2*(m : ℝ)+1) * (1 / C.P j) ≤ C.R.measure.real (B.core m j) := by
  let D := Ico m (C.P j - (m+1))
  have hd : D ⊆ range (C.P j) :=
    fun a ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le (Nat.sub_le _ _))
  have he : B.core m j = B.level j ⁻¹' (D : Set ℕ) := by
    ext x
    change m ≤ B.level j x ∧ B.level j x + m + 1 < C.P j ↔ B.level j x ∈ D
    rw [mem_Ico]
    omega

  rw [he,B.mass _ _ hd]
  have hh : C.P j ≤ D.card + (2*m+1) := by
    unfold D; rw [Nat.card_Ico]; omega
  have hr : (C.P j : ℝ) ≤ D.card + (2*(m : ℝ)+1) := by exact_mod_cast hh
  have hp : 0 < (C.P j : ℝ) := Nat.cast_pos.mpr (C.positive j)
  field_simp
  linarith

def regular (x : X) : Prop := ∀ m, ∀ᶠ j in atTop, x ∈ B.core m j

theorem regular_meas : MeasurableSet {x | B.regular x} := by
  have he : {x | B.regular x} = ⋂ m, ⋃ n : ℕ, ⋂ j ≥ n, B.core m j := by
    ext; simp [regular,eventually_atTop]
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => B.core_meas m j

theorem ae_regular {b : ℝ} (hb : Budget (fun j => 1/(C.P j : ℝ)) b) :
    ∀ᵐ x ∂C.R.measure, B.regular x := by
  apply ae_all_iff.mpr
  intro m
  exact ((hb.scale (show 0 < 2*(m : ℝ)+1 by positivity)).good (B.core_meas m)
    (B.core_mass m)).2

end Witness.Tower.Plan
