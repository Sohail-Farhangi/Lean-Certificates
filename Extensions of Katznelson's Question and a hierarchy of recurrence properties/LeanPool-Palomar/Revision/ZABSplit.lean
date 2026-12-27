module
public import Revision.ZABExtract

/-! Removing the unique factor that can coincide with a given pivot. -/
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
theorem Bunch.split (h : F.Bunch Y i Q z) (hw : Within d Q) (hn : ¬ Fresh i p Q) :
    ∃ W x y, Within d W ∧ Fresh i p W ∧ F.Bunch Y i W y ∧
      Letter Y (F.group i p) x ∧ z = x*y := by
  unfold Fresh at hn
  push Not at hn
  obtain ⟨a,ha,he⟩ := hn
  obtain ⟨x,y,hx,hy,hz⟩ := h.extract ha
  refine ⟨Q \ {a},x,y,fun _ h => hw _ h.1,?_,hy,?_,hz.trans (mul_comm _ _)⟩
  · intro q hq hn
    exact hq.2 (Set.mem_singleton_iff.mpr (h.distinct q hq.1 a ha (hn.symm.trans he)))
  rw [F.same he]
  exact hx.1
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
