module
public import Revision.UComponents

/-! Both measurable dichotomies with the almost-every-component quantifier. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open ZeroCase Hull Stack Drive
theorem all_tower_conclusions :
    ∃ S : Set ℕ, 0 ∉ S ∧ (∀ Y, ByComponents DistalTower Y → AdmissibleReturns S Y) ∧
      LinearPointwise S ∧ ZeroCase.Witness S := by
  obtain ⟨S,hz,hp,hl,hn⟩ := tower_witness
  exact ⟨S,hz,fun _ => component_transfer hp,hl,hn⟩

theorem finite_tower_conclusions {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (Stack.X n)),
      (∀ Y, ByComponents (RankAtMost n) Y → AdmissibleReturns R Y) ∧
      Revised.Strict g.home ∧ RankLE (n+1) (Run g) ∧ ¬ (Run g).Recurrent R := by
  obtain ⟨R,g,hp,hs,hr,hn'⟩ := tower_conclusion hn
  exact ⟨R,g,fun _ => component_transfer hp,hs,hr,hn'⟩

end Katznelson.Lifting
end
