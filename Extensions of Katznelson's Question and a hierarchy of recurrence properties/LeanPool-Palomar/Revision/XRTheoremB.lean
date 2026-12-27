module
public import Revision.XRHeight
public import Revision.JResults

/-! Theorem B with spectral and over-base data for the very same unique invariant law. The lower bound rules out the broader class of arbitrary quotients at each step. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Stack
def CompactSharp (n : ℕ) (g : Motion (Stack.X n)) :=
  ∃ (ν : ProbabilityMeasure (Stack.X n)) (he : (Run g).ErgodicLaw ν),
    CompactHeight (n+1) (measured he.1) ∧ ¬ ByComponents (SkewRank n) (measured he.1)

theorem fullB {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (Stack.X n)), 0 ∉ R ∧
      (∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → RankLE n T → OpenReturns R T) ∧
      TopTests n R ∧ Revised.Strict g.home ∧ ExactRank (n+1) (Run g) ∧
      ¬ (Run g).Recurrent R ∧ CompactSharp n g := by
  obtain ⟨R,g,hz,hp,ho,ht,hs,hr,hnr,ν,he,_,hl⟩ := Lifting.theoremB hn
  exact ⟨R,g,hz,hp,ho,ht,hs,hr,hnr,ν,he,
    compact_height hr.1 ((Paper.minimal_iff _).mpr hs.1) he,hl⟩


end Katznelson.Lifting
end
