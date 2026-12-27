module
public import Revision.YBOnce

/-! For each minimal distal system and each open set separately, even one simultaneous hit suffices to get arbitrarily late returns along the very same S. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive

variable {X : Set ZeroCase.Ω}

theorem localize (C : ZeroCase.Record X) {F : List Poly}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    {T : System Y} (ht : T.Minimal) (hd : Distal T) {U : Set Y} (ho : IsOpen U)
    {b : ℤ} {x : Y} (hx : x ∈ U) (hf : ∀ p ∈ F, T (p.eval b) x ∈ U) (L : ℕ) :
    ∃ t ∈ C.S, L < t ∧ ∃ y ∈ U, ∀ p ∈ F, T (p.eval (t:ℤ)) y ∈ U := by
  classical
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := ⟨x⟩
  obtain ⟨μ,he⟩ := T.ergodic_exists
  have hp : Host (measured he.1) := ⟨Y,‹_›,‹_›,‹_›,‹_›,‹_›,T,μ,he,ht,hd,rfl⟩
  obtain ⟨J,h⟩ := realize (measured he.1)
  have hu := positive_open ht he.1 ho ⟨x,hx⟩
  have hb : (measured he.1).Pos (events (measured he.1) U F b) := by
    refine positive_open ht he.1 ?_ ⟨x,hx,hf⟩
    rw [show events (measured he.1) U F b = U ∩ ⋂ p ∈ F.toFinset, T (p.eval b) ⁻¹' U by
      ext y; simp [events,measured]]
    exact ho.inter (isOpen_biInter_finset fun _ _ => ho.preimage (T.cont _))
  obtain ⟨K,δ,hδ,hh⟩ := many (FinitePattern.strong (based_of_distal hd ht he)) hb
  have hm := FinitePattern.mean (fun _ => measureReal_nonneg) hδ hh (box_law hu h F)
  obtain ⟨t,hS,hL,_,hv⟩ := send_positive (F:=F) C (proposition21_1 (windows C)) hp hu
    ⟨_,hm,box_law hu h F⟩ L
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hv.ne'
  exact ⟨t,hS,hL,y,hy⟩


end Katznelson.Lifting.Averaging.Positive
end
