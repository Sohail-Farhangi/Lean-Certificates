module

public import PMix.ReelPair

/-! # The backwards level map is a bijection -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

theorem all_atKey {P : B.Space → Prop} (h : ∀ y, ∀ p : B.pair y, P (B.atKey y p)) :
    ∀ x, P x := fun x ↦ Eq.mp (congrArg P (B.put_read x)) (h _ _)

theorem at_inj (y : Y) : Function.Injective (B.atKey y) := by
  intro p q h
  exact (A.Frame (B.state y)).snapshot_emb.injective (congrArg B.view h)

theorem key_at (y : Y) (p : B.pair y) : B.key (B.atKey y p) = y := rfl

theorem bij : Function.Bijective B.back := by
  constructor
  · intro a b
    induction a using B.all_atKey with | _ y p =>
    induction b using B.all_atKey with | _ z q =>
    intro h
    rw [B.back_put,B.back_put] at h
    have he := congrArg B.key h
    rw [B.key_at,B.key_at] at he
    obtain rfl := B.step.symm.injective he
    exact congrArg _ ((B.roll y).injective (B.at_inj _ h))
  refine B.all_atKey (P := fun a ↦ ∃ b, B.back b = a) ?_
  intro y
  obtain ⟨z,rfl⟩ := B.step.symm.surjective y
  intro p
  obtain ⟨q,rfl⟩ := (B.roll z).surjective p
  exact ⟨B.atKey z q,B.back_put z q⟩

end Reel
end PMix.Reversal.Atlas
