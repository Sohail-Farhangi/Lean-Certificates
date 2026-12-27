module
public import Revision.ZABCouple

/-! Relative independence of distinct polynomial labels at one grade. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
theorem Stage.independent (s : F.Stage Y i d) (h : F.Bunch Y i Q z) (hw : Within d Q)
    (hne : Q.Nonempty) : Y.e z = 0 := by
  by_contra hn
  let T : Family := {Q | Within d Q ∧ Q.Nonempty ∧ ∃ z, F.Bunch Y i Q z ∧ Y.e z ≠ 0}
  apply Branch.stop (i+1) d T
  refine ⟨⟨Q,hw,hne,z,h,hn⟩,?_⟩
  rintro Q ⟨hw,hne,z,h,hz⟩
  refine ⟨hne,h.finite,h.distinct,?_,?_⟩
  · intro p hp q hq
    exact (show Branch.Near (d+1) p q from minus (hw _ hp) (hw _ hq)).up (by omega)
  intro p hp
  have hq := only_one h hz hp
  have hw' : Within d (Q \ {p}) := fun _ h' => hw _ h'.1
  have hf : Fresh i p (Q \ {p}) := by
    intro q hq' hh
    exact hq'.2 (Set.mem_singleton_iff.mpr (h.distinct p hp q hq'.1 hh).symm)
  obtain ⟨x,w,hx,hb,rfl⟩ := h.extract hp
  have hr := F.reduce (s.member (hw p hp)) hx.1 hz
  obtain ⟨n,hn,W,hW,ht,hw2⟩ := (hr.and_eventually (hb.couple s hw' (hw p hp) hf)).exists
  refine ⟨W,⟨ht.within hw' (hw p hp),hq.mono hW,_,hw2,hn⟩,?_⟩
  intro r hr
  obtain ⟨u,hu,he,hh⟩ := ht.next hf _ hr
  exact ⟨u,hu.1,he,hh⟩
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
