module
public import Revision.YDStep
public import Revision.YDLimit
public import Revision.YTTop

/-! Centered polynomial multiple recurrence with uniformly bounded dilations in every based tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial

theorem strong {Z : Process} (h : BasedTower Z) : Strong Z := by
  induction h with
  | point hz => exact one hz
  | step _ _ s ih =>
    obtain ⟨K,_,_,_,_,_,_,ν,_,_,_,a,p,_⟩ := s
    exact step a p ih
  | limit X _ b ih =>
    refine limit b ?_
    rintro _ ⟨i,rfl⟩
    exact ih i


end Katznelson.Lifting.Averaging.FinitePattern
end
