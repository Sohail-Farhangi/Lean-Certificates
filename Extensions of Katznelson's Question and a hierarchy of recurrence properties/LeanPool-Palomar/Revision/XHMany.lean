module
public import Revision.XHLaw
public import Revision.XHGood

/-! Simultaneity and the order of the two dependent phase tests in §16.2. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Matrix

/-- The inner test on s may depend on t, even when finitely many
previously chosen translation rules are to hold simultaneously. -/
theorem simultaneous_tests {ι : Type} [Finite ι] (F : ι → ℤ → ℤ → Prop)
    (h : ∀ i, ∀ᶠ t in around, ∀ᶠ s in around, F i t s) :
    ∃ H : Set Phase, H.Finite ∧ (∀ f ∈ H, Linear f) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℤ, (∀ f ∈ H, ‖(f t : UnitAddCircle)‖ < ε) →
      ∃ K : Set Phase, K.Finite ∧ (∀ f ∈ K, Linear f) ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ s : ℤ, (∀ f ∈ K, ‖(f s : UnitAddCircle)‖ < δ) → ∀ i, F i t s := by
  have hall : ∀ᶠ t in around, ∀ᶠ s in around, ∀ i, F i t s := by
    filter_upwards [eventually_all.mpr h] with t ht
    exact eventually_all.mpr ht
  obtain ⟨H,hf,hl,ε,he,ht⟩ := (phase_iff _).mp hall
  exact ⟨H,hf,hl,ε,he,fun t h' => (phase_iff _).mp (ht t h')⟩

theorem closed_good {G : Type} [Group G] [TopologicalSpace G] (T : G) (Z : Lifting.Process) :
    IsClosed {d | PrintedGood T Z d} := by
  simp only [printed_iff]
  exact Lifting.closed _ _

end Katznelson.Expressions.Printed
end
