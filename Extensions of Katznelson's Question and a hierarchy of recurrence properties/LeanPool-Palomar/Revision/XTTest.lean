module
public import Revision.XTPairs

/-! §29. The zero-entropy question and its two-point specialization. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Configurations
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Dynamics

/-- `restrict = true` tests only zero topological entropy. Both test classes are minimal. -/
def Test (restrict : Bool) (A : Set (Finset ℤ)) : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X ≃ₜ X),
    (action T).Minimal → (restrict = true → coverEntropy T Set.univ = 0) →
      Good A (action T)

/-- The open statement in the paper. This is a proposition, not an assumption. -/
def conjecture29_1 : Prop :=
  ∀ A : Set (Finset ℤ), invariant A → (∃ n : ℕ, ∀ F ∈ A, F.card ≤ n) →
    Test true A → Test false A

def Single (restrict : Bool) (R : Set ℕ) : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X ≃ₜ X),
    (action T).Minimal → (restrict = true → coverEntropy T Set.univ = 0) →
      (action T).Recurrent R

theorem pair_test (restrict : Bool) (R : Set ℕ) :
    Test restrict (pairs R) ↔ Single restrict R := by
  constructor
  · intro h X _ _ _ T ht h0
    exact (pairs_iff _ _).mp (h T ht h0)
  · intro h X _ _ _ T ht h0
    exact (pairs_iff _ _).mpr (h T ht h0)

/-- Specialization only. No open implication is asserted unconditionally. -/
theorem single_specialization (h : conjecture29_1) (R : Set ℕ) :
    Single true R → Single false R := by
  intro ht
  apply (pair_test false R).mp
  exact h _ (pairs_invariant R) ⟨2,fun F hf => (pairs_card R F hf).le⟩
    ((pair_test true R).mpr ht)

end Katznelson.Paper.Configurations
end
