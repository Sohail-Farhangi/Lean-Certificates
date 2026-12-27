module
public import Revision.ZMeet

/-! Repetition in a finite list of possible intersections, including the backwards ones. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
theorem repeat_pair {α : Type} (f : ℤ → α) (hf : (Set.range f).Finite)
    (p : α → Prop) (hp : ∃ᶠ n in atTop, p (f n)) :
    ∃ n m : ℤ, n < m ∧ p (f n) ∧ f m = f n ∧ f (-m) = f (-n) := by
  let b : ℤ → Set.range f × Set.range f := fun n => (⟨f n,n,rfl⟩,⟨f (-n),-n,rfl⟩)
  have : Finite (Set.range f) := hf
  have h : ∃ᶠ n in atTop, ∃ x, b n = x ∧ p (f n) :=
    hp.mono fun n hn => ⟨_,rfl,hn⟩
  obtain ⟨x,hx⟩ := frequently_exists.mp h
  obtain ⟨n,hn,hn'⟩ := hx.exists
  obtain ⟨m,⟨hm,_⟩,hgt⟩ := (hx.and_eventually (eventually_gt_atTop n)).exists
  have e := hm.trans hn.symm
  exact ⟨n,m,hgt,hn',congrArg (fun a => a.1.val) e,congrArg (fun a => a.2.val) e⟩

end Katznelson.Lifting.Averaging.ZeroMean
end
