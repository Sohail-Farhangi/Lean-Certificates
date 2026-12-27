module
public import Revision.ZABIndependent

/-! Independence remains valid against one uncentered letter at the pivot. -/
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
theorem Stage.test (s : F.Stage Y i d) (h : F.Bunch Y i Q z) (hw : Within d Q)
    (hne : Q.Nonempty) (hp : p.natDegree ≤ d+1) (hf : Fresh i p Q)
    (hx : Letter Y (F.group i p) x) : Y.e (x*z) = 0 := by
  have hl : F.Lit Y i p (x-Y.e x) := ⟨hx.center (F.ergodic _ _) (s.stable hp),
    by rw [map_sub,Y.idemp,sub_self]⟩
  have hw' : Within d (insert p Q) := by
    intro q hq
    rcases Set.mem_insert_iff.mp hq with he|he
    · rwa [he]
    exact hw _ he
  have ht := s.independent (Bunch.add hl hf h) hw' ⟨p,Set.mem_insert _ _⟩
  rwa [sub_mul,map_sub,Y.pull _ (Y.mem x),s.independent h hw hne,mul_zero,sub_zero] at ht

theorem Comes.fresh {n : ℤ} (h : Comes q n Q W) (hf : Fresh i q Q) : Fresh i q W := by
  intro a ha
  obtain ⟨u,hu,e⟩ := h _ ha
  rcases e with e|e <;> rw [e]
  · exact hf _ hu
  intro hn
  have he : spin q n q = q := by simp [spin]
  exact hf u hu (preserve_spin (n:=n) (q:=q) (by rwa [he]))
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
