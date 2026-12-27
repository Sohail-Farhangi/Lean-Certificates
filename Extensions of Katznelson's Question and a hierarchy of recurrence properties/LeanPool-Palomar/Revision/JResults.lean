module
public import Revision.JTransfer

/-! Theorems B and C. Measurable, topological, pointwise, and witness clauses hold for the same sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Stack ZeroCase

theorem theoremB {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (Stack.X n)), 0 ∉ R ∧
      (∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → RankLE n T → OpenReturns R T) ∧
      TopTests n R ∧ Revised.Strict g.home ∧ ExactRank (n+1) (Run g) ∧
      ¬ (Run g).Recurrent R ∧ SkewSharp n g := by
  obtain ⟨R,g,hz,ht,hp,hw⟩ := skew_theoremB hn
  exact ⟨R,g,hz,hp,fun _ => finite_open hp,ht,hw⟩

theorem theoremC :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ Y, ByComponents SkewTower Y → AdmissibleReturns S Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → Distal T → OpenReturns S T) ∧
      LinearPointwise S ∧ ZeroCase.Witness S := by
  obtain ⟨S,hz,hp,hw⟩ := all_skew_tower_conclusions
  exact ⟨S,hz,hp,fun _ => distal_open hp,hw⟩

end Katznelson.Lifting
end
