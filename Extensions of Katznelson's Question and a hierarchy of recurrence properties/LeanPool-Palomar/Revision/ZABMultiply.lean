module
public import Revision.ZABBundle
public import Revision.ZABSplit

/-! The span of the separated products is a subalgebra. -/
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
namespace Stage
variable (s : F.Stage Y i d)
include s
theorem times_atom (hp : p.natDegree ≤ d+1) (hx : Letter Y (F.group i p) x)
    (hz : z ∈ F.atoms Y i d) : x*z ∈ F.space Y i d := by
  obtain ⟨Q,hw,h⟩ := hz
  by_cases hf : Fresh i p Q
  · exact s.times h hw hp hf hx
  obtain ⟨W,y,u,hw',hf',hb,hy,rfl⟩ := h.split hw hf
  rw [← mul_assoc]
  exact s.times hb hw' hp hf' (hx.mul (F.ergodic _ _) (s.stable hp) hy)

theorem times_span (hp : p.natDegree ≤ d+1) (hx : Letter Y (F.group i p) x)
    (hz : z ∈ F.space Y i d) : x*z ∈ F.space Y i d := by
  unfold space at hz
  induction hz using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | mem _ h => exact s.times_atom hp hx h

theorem include_letter (hp : p.natDegree ≤ d+1) (hx : Letter Y (F.group i p) x) :
    x ∈ F.space Y i d := by
  simpa using s.times_span hp hx (base_mem Y.S.one_mem)

theorem mul (hx : x ∈ F.space Y i d) (hz : z ∈ F.space Y i d) :
    x*z ∈ F.space Y i d := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | mem _ h =>
    obtain ⟨Q,hw,hb⟩ := h
    induction hb with
    | base hy =>
      have hp : (0:Poly).natDegree ≤ d+1 := by simp
      exact s.times_span hp (Letter.from_base (s.stable hp) hy) hz
    | @add p Q _ _ hl _ _ ih =>
      rw [mul_assoc]
      exact s.times_span (hw _ (Set.mem_insert _ _)) hl.1 (ih fun _ h => hw _ (Set.mem_insert_of_mem _ h))
end Stage
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
