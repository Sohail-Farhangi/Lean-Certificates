module
public import Revision.UPWin
public import Revision.UPMin

/-! Track finitely many translates and refine a simultaneous return to an open set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}
variable {K : Type} [TopologicalSpace K] {Y : Set (Array A K)}
    {p : Ultra} {W : Set ℤ} {F : Set A.Row} {v : A.Row}

def All (Y U : Set (Array A K)) (p : Ultra) (W : Set ℤ) (F : Set A.Row) (I : Finset A.Row) :=
  ∃ (B : Set (Array A K)) (D : Set ℤ), IsOpen B ∧ (Y ∩ B).Nonempty ∧ D.Finite ∧
    (∀ d ∈ D, GoodSum A p W d) ∧
    ∀ a ∈ I, ∃ d ∈ D, ∀ x ∈ Y ∩ B, ∀ r ∈ F, r ≠ 0 →
      shift A a (shift A (diff d r) x) ∈ U

theorem win_open (h : Win Y p F) (hf : F.Finite) {B : Set (Array A K)}
    (ho : IsOpen B) (hb : (Y ∩ B).Nonempty) (hw : W ∈ baseF p) :
    ∃ s ∈ W, ∃ V : Set (Array A K), IsOpen V ∧ (Y ∩ V).Nonempty ∧
      ∀ x ∈ V, ∀ r ∈ F, shift A (diff s r) x ∈ B := by
  obtain ⟨s,hs,x,hx,hh⟩ := h B ho hb W hw
  refine ⟨s,hs,⋂ r ∈ F, shift A (diff s r) ⁻¹' B, hf.isOpen_biInter
    (fun r _ => ho.preimage (shift_cont A _)),⟨x,hx.1,?_⟩,?_⟩
  · refine Set.mem_iInter₂.mpr fun r hr => ?_
    by_cases hne : r = 0
    · subst r
      simpa [diff] using hx.2
    exact hh _ hr hne
  exact fun z hz r hr => Set.mem_iInter₂.mp hz r hr


end PET

end RegisterAction

end Katznelson.Lifting
end
