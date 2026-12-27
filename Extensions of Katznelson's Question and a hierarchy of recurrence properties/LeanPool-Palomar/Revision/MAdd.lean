module
public import Revision.MSkew

/-! Adjoining a Haar coordinate to a tower under uniqueness of the invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {Z : Process} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : System Y} {μ : ProbabilityMeasure Y}
    {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]

theorem add_level {m : ℕ} (hZ : Height m Z) (hz : Z.Ergodic)
    (hu : ∃! η, S.InvariantLaw η) (he : S.ErgodicLaw μ)
    (e : Y ≃ᵐ Z.Y × K) (c : ℤ → Z.Y → K) (hc : ∀ t, Measurable (c t))
    (hd : ∀ t y, e (S t y) = skew Z c t (e y)) :
    Height (m+1) (measured he.1) := by
  have : (CompactGrid.law (G:=K)).IsOpenPosMeasure := by
    unfold CompactGrid.law
    infer_instance
  exact ⟨Z,hZ,hz,coordinate_step (pair_ergodic he) e (skew_measure hu he.1 e c hc hd) c hc hd⟩

def seed : Process := ⟨Unit,inferInstance,Measure.dirac (),inferInstance,
  fun _ => id,fun _ => rfl,fun _ _ _ => rfl,fun _ => MeasurePreserving.id _⟩

end Katznelson.Lifting
end
