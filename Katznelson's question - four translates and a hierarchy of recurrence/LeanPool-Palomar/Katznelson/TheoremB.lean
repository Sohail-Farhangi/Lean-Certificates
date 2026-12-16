module
public import Katznelson.ListMoment
public import Katznelson.Thresholds

/-! Theorem B and Corollary 14.1. The sequence of ranks and the finite randomizing tables are both constructed, not assumed. -/
@[expose] public section
noncomputable section
namespace Katznelson

/-- Theorem B, including the homeomorphism of the entire ergodic boundary.
The lower bound on other witnesses is cardinal, not a topological embedding. -/
theorem theoremB : Prescription := by
  intro S hne hs
  obtain ⟨P⟩ := Routing.plan hne
  exact ⟨_,Routing.Layout.conclude P (Refresh.layout Routing.assemble)
    Routing.schedule hs (Refresh.moments P Routing.schedule)⟩

open Filter Topology

/-- Corollary 14.1(i). -/
theorem finite_step (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRn n R ∧ ¬ TRn (n+1) R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) :=
  consecutive theoremB n

/-- Corollary 14.1(ii). The non-limit terms are the images of positive integers. -/
theorem countable_step :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRfin R ∧ ¬ TRcount R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) :=
  finite_countable theoremB

/-- Corollary 14.1(iii), with exact cardinality for every minimal witness. -/
theorem cantor_step :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRcount R ∧ ¬ TopRec R ∧ HasContinuumWitnesses R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) :=
  countable_continuum theoremB

end Katznelson
end
