module
public import Revision.XDSolve
public import Revision.XDSymmetric

/-! One affine substitution rule simultaneously kills all required symmetric tensors of positive order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

theorem simultaneous (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    (D : Finset (R × ℕ)) :
    ∃ u : Mix g, ∀ a ∈ D, g ∣ a.1 → 0 < a.2 →
      u.effect (fun _ => 0) (tensorPower (Fin a.2) a.1) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨.unit _,by simp⟩
  | @insert a D _ ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases h : g ∣ a.1 ∧ 0 < a.2
    · have : Nonempty (Fin a.2) := ⟨⟨0,h.2⟩⟩
      obtain ⟨v,hv⟩ := solve hg hs (Fin a.2) _ _ _ ((power_regular _ h.1).stable u)
      refine ⟨v.after u,?_⟩
      intro b hb hd hp
      rw [Mix.combine]
      rcases mem_insert.mp hb with rfl|hb
      · exact hv
      rw [hu b hb hd hp,Mix.kill]
    refine ⟨u,?_⟩
    intro b hb hd hp
    rcases mem_insert.mp hb with rfl|hb
    · exact (h ⟨hd,hp⟩).elim
    exact hu b hb hd hp


end Katznelson.Substitutions
end
