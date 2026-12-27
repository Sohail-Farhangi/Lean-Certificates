module
public import Revision.XRSpectrum
public import Revision.XHeight

/-! Compact towers recorded with both a skew-product presentation over the chosen projection and the relative discrete spectrum test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull
def CompactHeight : ℕ → Process → Prop
  | 0,Y => Subsingleton Y.Y
  | n+1,Y => ∃ Z, CompactHeight n Z ∧ Z.Ergodic ∧
      ∃ p : Levels.Factor Y Z, BasedStep (Z:=Z) (Y:=Y) p.π ∧ Fibres.RelDiscrete p

theorem compact_height_iff {n : ℕ} {Y : Process} :
    CompactHeight n Y ↔ OverHeight n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [CompactHeight,OverHeight]
    constructor
    · rintro ⟨Z,hz,he,p,hp,_⟩
      exact ⟨Z,ih.mp hz,he,p,hp⟩
    rintro ⟨Z,hz,he,p,hp⟩
    exact ⟨Z,ih.mpr hz,he,p,hp,Fibres.relative_spectrum p hp⟩

theorem compact_height {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : System X} {μ : ProbabilityMeasure X}
    (hr : RankLE n T) (ht : T.Minimal) (he : T.ErgodicLaw μ) :
    CompactHeight n (measured he.1) :=
  compact_height_iff.mpr (over_height hr ht he)


end Katznelson.Lifting
end
