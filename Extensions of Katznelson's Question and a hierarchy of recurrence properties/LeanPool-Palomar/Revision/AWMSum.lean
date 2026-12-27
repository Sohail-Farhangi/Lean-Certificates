module
public import Revision.AWMean

/-! Finite summation and weight averaging commute with a positive mean. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
namespace Mean
variable {X : Type} (M : Mean X)
theorem sub {f g : X → ℝ} (hf : Bnd f) (hg : Bnd g) :
    M.E (fun x => f x - g x) = M.E f - M.E g := by
  have hh := M.add hf (hg.scale (-1))
  rw [M.scale hg] at hh
  simpa [sub_eq_add_neg] using hh

theorem total {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i, Bnd (f i)) :
    Bnd (fun x => ∑ i ∈ s, f i x) ∧
      M.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨Bnd.const _,M.const _⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(h a).add ih.1, by rw [M.add (h a) ih.1,ih.2]⟩

theorem avg (α : Weight) {f : ℤ → X → ℝ} (h : ∀ n, Bnd (f n)) :
    M.E (fun x => α.avg (fun n => f n x)) = α.avg (fun n => M.E (f n)) := by
  simp only [Weight.avg,smul_eq_mul]
  rw [(M.total Finset.univ (fun i => (h (α.t i)).scale (α.w i))).2]
  exact Finset.sum_congr rfl fun i _ => M.scale (h _) _

end Mean
end Walsh

end Katznelson.Lifting.Averaging
end
