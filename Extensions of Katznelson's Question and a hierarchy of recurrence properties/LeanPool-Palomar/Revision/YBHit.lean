module
public import Revision.YBCenter
public import Revision.YBNear

/-! A qualitative single-parameter hit suffices; the parameter is allowed to be negative or even zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive

def Hit (F : List Poly) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] (T : System Y),
    T.Minimal → Distal T → ∀ U, IsOpen U → U.Nonempty →
    ∃ b : ℤ, ∃ x ∈ U, ∀ p ∈ F, T (p.eval b) x ∈ U

theorem hit_pos {F : List Poly} (h : Hit F)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : System Y} {μ : ProbabilityMeasure Y}
    (he : T.ErgodicLaw μ) (ht : T.Minimal) (hd : Distal T)
    {U : Set Y} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ b, (measured he.1).Pos (events (measured he.1) U F b) := by
  classical
  obtain ⟨b,x,hx,hh⟩ := h T ht hd U ho hn
  refine ⟨b,positive_open ht he.1 ?_ ⟨x,hx,hh⟩⟩
  rw [show events (measured he.1) U F b = U ∩ ⋂ p ∈ F.toFinset, T (p.eval b) ⁻¹' U by
    ext y; simp [events,measured]]
  exact ho.inter (isOpen_biInter_finset fun _ _ => ho.preimage (T.cont _))

theorem hit_of_integer {F : List Poly} {b : ℤ} (hb : ∀ p ∈ F, p.eval b = 0) : Hit F := by
  intro Y _ _ _ T _ _ U _ hn
  obtain ⟨x,hx⟩ := hn
  exact ⟨b,x,hx,fun p hp => by rw [hb p hp,T.zero]; exact hx⟩


end Katznelson.Lifting.Averaging.Positive
end
