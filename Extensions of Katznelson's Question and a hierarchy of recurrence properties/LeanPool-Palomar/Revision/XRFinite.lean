module
public import Revision.YQFactor

/-! Finite invariant modules with bounded coefficients over the given lower factor. Both directions of time are included. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Y Z : Process} (q : Levels.Factor Y Z)

def Family {ι : Type} [Fintype ι] (u : ι → B Y.μ) :=
  ∀ n : ℤ, ∀ i, ∃ a : ι → B Z.μ,
    B.pull (Y.mp n) (u i) = ∑ j, B.pull q.mp (a j) * u j

def Member (x : B Y.μ) :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → B Y.μ), Family q u ∧
    ∃ a : ι → B Z.μ, x = ∑ j, B.pull q.mp (a j) * u j

theorem base_member (x : B Z.μ) : Member q (B.pull q.mp x) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ _ => ⟨fun _ => 1,?_⟩,fun _ => x,?_⟩ <;> simp

theorem family_mem {ι : Type} [Fintype ι] {u : ι → B Y.μ} (h : Family q u) (i : ι) :
    Member q (u i) := by
  classical
  refine ⟨ι,‹_›,u,h,fun j => if j = i then 1 else 0,?_⟩
  simp [apply_ite]


end Katznelson.Lifting.Fibres
end
