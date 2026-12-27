module
public import Revision.AWMSum

/-! Sampling one extra integer in the hidden variable, with a specified shift and finite weight. -/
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

def stamp (i : ℕ) (t : ℤ) (x : Key) : Key
  | 0 => (i,t)
  | k+1 => x k

theorem tail_stamp (i : ℕ) (t : ℤ) (x : Key) : tail (stamp i t x) = x := rfl

theorem Bnd.stamp {f : Key → ℝ} (h : Bnd f) (i : ℕ) (t : ℤ) :
    Bnd (fun x => f (Walsh.stamp i t x)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun _ => hc _⟩

variable (M : Mean Key) (i : ℕ) (α : Weight)

def sample : Mean Key where
  E f := α.avg fun t => M.E fun x => f (stamp i t x)
  const c := by simp only [M.const,avg_const]
  add hf hg := by
    simp_rw [M.add (hf.stamp _ _) (hg.stamp _ _)]
    exact α.avg_add _ _
  scale hf c := by
    simp_rw [M.scale (hf.stamp _ _) c]
    simp only [avg,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  mono hf hg h := α.monotone fun _ => M.mono (hf.stamp _ _) (hg.stamp _ _) (fun _ => h _)

theorem sample_E (f : Key → ℝ) :
    (sample M i α).E f = α.avg fun t => M.E fun x => f (stamp i t x) := rfl

end Walsh

end Katznelson.Lifting.Averaging
end
