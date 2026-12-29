module
public import Revision.XI2Tower
public import Covers.Tracks
public import Covers.Obstruct
public import Covers.Poly
public import Revision.PaperDistal

/-! Theorem C. One and the same set satisfies all clauses, with a four-translate witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Lifting Paper

open ZeroCase ZeroCase.Clock ShortCover Lifting.Averaging Lifting.Averaging.Positive

theorem paperC_four :
    ∃ S : Set ℕ, 0 ∉ S ∧
      (∀ Y, Mixture JoinedTower Y → AdmissibleReturns S Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → Distal T → OpenReturns S T) ∧
      LinearPointwise S ∧ JointPointwise S ∧
      (∀ F, Works S F ↔ JointRoot F) ∧ ZeroCase.Clock.CoveredObstruction S := by
  obtain ⟨M⟩ := margin
  obtain ⟨p,A,hA⟩ := ZeroCase.Clock.model M.dpos
  obtain ⟨X,⟨C⟩,hX⟩ := build A (by rw [hA]; exact fun x hx => hx.1)
  rw [hA] at hX
  have hp := ZeroCase.Clock.admissible C p M
  exact ⟨times C p M,fun h => (lt_irrefl 0) h.1,
    fun Y h => hp Y (h.components.mono fun _ e => e.skew),fun _ => distal_open hp,
    pointwise C p M,joint C p M,fun F =>
      ⟨necessary,fun hf => near_five C p M (near_of_hit (jointly_intersective hf))⟩,
    ZeroCase.Clock.obstruction C p M hX⟩

end Katznelson.Revised
end
