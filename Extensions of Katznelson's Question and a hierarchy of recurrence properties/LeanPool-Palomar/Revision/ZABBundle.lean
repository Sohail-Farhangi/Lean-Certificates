module
public import Revision.ZABFixed

/-! The linear span of products at the current grade. -/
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
def atoms (F : Drift φ) (Y : Base φ) (i d : ℕ) :=
  {z : R | ∃ Q, Within d Q ∧ F.Bunch Y i Q z}

def space (F : Drift φ) (Y : Base φ) (i d : ℕ) := Submodule.span ℝ (F.atoms Y i d)

theorem Bunch.mem (h : F.Bunch Y i Q z) (hw : Within d Q) : z ∈ F.space Y i d :=
  Submodule.subset_span (show z ∈ F.atoms Y i d from ⟨Q,hw,h⟩)

theorem base_mem (hx : x ∈ Y.S) : x ∈ F.space Y i d :=
  (Bunch.base hx).mem (by simp [Within])

theorem Bunch.scale (h : F.Bunch Y i Q z) (hx : x ∈ Y.S) : F.Bunch Y i Q (x*z) := by
  induction h with
  | base hu => exact Bunch.base (Y.S.mul_mem hx hu)
  | add hl hf _ ih => rw [mul_left_comm]; exact Bunch.add hl hf ih

theorem Within.extend (hw : Within d Q) (hp : p.natDegree ≤ d+1) :
    Within d (insert p Q) := by
  intro a ha
  rcases Set.mem_insert_iff.mp ha with ha|ha
  · rwa [ha]
  exact hw _ ha

theorem Stage.times (s : F.Stage Y i d) (h : F.Bunch Y i Q z) (hw : Within d Q)
    (hp : p.natDegree ≤ d+1) (hf : Fresh i p Q) (hx : Letter Y (F.group i p) x) :
    x*z ∈ F.space Y i d := by
  have hl : F.Lit Y i p (x-Y.e x) := ⟨hx.center (F.ergodic _ _) (s.stable hp),
    by rw [map_sub,Y.idemp,sub_self]⟩
  have h' := (F.space Y i d).add_mem ((Bunch.add hl hf h).mem (hw.extend hp))
    ((h.scale (Y.mem x)).mem hw)
  rwa [sub_mul,sub_add_cancel] at h'
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
