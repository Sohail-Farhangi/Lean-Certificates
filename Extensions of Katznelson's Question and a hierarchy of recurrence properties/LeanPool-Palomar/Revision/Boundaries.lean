module
public import Katznelson.Literal
public import Katznelson.PrintedSteps

/-! The boundary theorem in the 23 December version. The lower bound on
an arbitrary witness is purely cardinal. The topology is prescribed only
on the invariant laws of the binary system constructed in the proof. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Paper Set MeasureTheory TopologicalSpace Filter Topology

theorem theoremD (P : Set Profile) (hne : P.Nonempty) (hc : IsClosed P) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] (T : Z ≃ₜ Z),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ Set.Nonempty U ∧ missed T R U) →
          Nonempty (P ↪ ergodics T)) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ ergodics (shift Y)) ∧ Y.one.Nonempty ∧ missed (shift Y) R Y.one :=
  prescription P hne hc

open Examples
/-- 28.1, using the printed lists of retained records, not an enlarged archive. -/
theorem corollary28 :
    (∀ n : ℕ, ∃ P : Routing.Plan (finiteProfiles n), OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRn n (exactSet P) ∧ ¬ TRn (n+1) (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary)) ∧
    (∃ P : Routing.Plan limitProfiles, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRfin (exactSet P) ∧ ¬ TRcount (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0))) ∧
    (∃ P : Routing.Plan Set.univ, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRcount (exactSet P) ∧ ¬ TopRec (exactSet P) ∧
      HasContinuumWitnesses (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Profile ≃ₜ Y.act.Boundary)) :=
  ⟨printed_finite, printed_limit, printed_all⟩

end Katznelson.Revised
end
