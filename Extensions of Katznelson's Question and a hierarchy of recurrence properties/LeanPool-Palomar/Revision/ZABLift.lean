module
public import Revision.ZABBundle

/-! The space spanned by the products is invariant under all affine reindexings of the prescribed degree. -/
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
theorem Stage.lift (s : F.Stage Y i d) (h : F.Bunch Y i Q z)
    {u : Poly} (hu : u.natDegree ≤ d) (t : ℤ) :
    F.Bunch Y i ((fun p => u + taylor t p) '' Q) (F.a u t z) := by
  have hr := s.respect (F.a u t) ⟨u,t,by simpa using hu,rfl⟩
  induction h with
  | base hz => rw [Set.image_empty]; exact Bunch.base (hr.mem hz)
  | @add p Q x z hx hf _ ih =>
    rw [Set.image_insert_eq,map_mul]
    refine Bunch.add ⟨hx.1.shift hr (F.transports _ _ _ _),?_⟩ ?_ ih
    · rw [← hr.eqv,hx.2,map_zero]
    rintro _ ⟨q,hq,rfl⟩ hh
    unfold Branch.Near at hh
    rw [add_sub_add_left_eq_sub,← map_sub,natDegree_taylor] at hh
    exact hf q hq hh
theorem Stage.invariant (s : F.Stage Y i d) {a : Sym R} (ha : a ∈ F.group d 0)
    (hz : z ∈ F.space Y i d) : a z ∈ F.space Y i d := by
  obtain ⟨u,t,hu,rfl⟩ := ha
  simp only [map_zero,add_zero,sub_zero] at hu
  unfold space at hz
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem y hy =>
    obtain ⟨Q,hw,hb⟩ := hy
    apply (s.lift hb hu t).mem
    rintro _ ⟨p,hp,rfl⟩
    exact plus_degree (hu.trans (Nat.le_succ _)) (by rw [natDegree_taylor]; exact hw _ hp)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
