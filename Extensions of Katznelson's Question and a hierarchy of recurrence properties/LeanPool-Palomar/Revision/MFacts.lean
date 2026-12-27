module
public import Revision.VResult
public import Katznelson.Factor

/-! Unique invariance descends to each compact metrizable factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open TopologicalSpace
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [CompactSpace X] [MetrizableSpace X] [MetrizableSpace Y]
    {T : System X} {S : System Y}

theorem factor_unique (π : Katznelson.Factor T S) (hu : ∃! μ, T.InvariantLaw μ) :
    ∃! ν, S.InvariantLaw ν := by
  obtain ⟨μ,hμ,he⟩ := hu
  refine ⟨_,π.invariant hμ,fun ν hν => ?_⟩
  obtain ⟨ρ,hρ,rfl⟩ := π.lift_invariant hν
  rw [he ρ hρ]

end Katznelson.Lifting
end
