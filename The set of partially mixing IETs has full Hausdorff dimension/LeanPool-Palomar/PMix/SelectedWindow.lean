module

public import PMix.BaseHeight

/-! # The sparse free estimate after the actual selection used for dimension -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Window PMix.Tree PMix.SectionMap
open scoped Matrix
namespace PMix.Reversal.Marking
open PMix.Rauzy

variable {n : ℕ} (M : Marking (n+1))

theorem qualified (hn : 2 ≤ n) (he : Even n) (d : ℕ) (hd : 0 < d) :
    ∃ F : Finset (M.sectionMap.Words d),
      ∀ (G : Finset (M.sectionMap.Words d)), F ⊆ G →
      ∀ (L : (M.sectionMap.S.blocks d hd).Selection (coneNormal M.sectionMap.S.base) G)
        (p : M.sectionMap.Words d) (hp : p ∈ G),
      let U := M.sectionMap.select L p hp
      ∃ δ, Qualified U.L.dictionary U.A ((1 : Row (n+2)) ᵥ* U.initial) δ := by
  obtain ⟨δ,h⟩ := M.rich (by omega) (he.add (by decide : Even 2))
  obtain ⟨F,hf⟩ := h d hd
  refine ⟨F,?_⟩
  intro G hFG L p hp
  have hr := hf L.label (fun i hi ↦ L.contains i (hFG hi))
  have hw := even_to_reversal n
  exact qualify (M.sectionMap.select L p hp).L.dictionary hr
    (fun i ↦ LatticeAction.words M.lattice_matrix (L.label i).val)
    (fun i ↦ M.grouped_positive hd (L.label i))
    (hw.tall (tall_one _)) (primitive_one.after hw.lattice)

end PMix.Reversal.Marking
