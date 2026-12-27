module
public import Revision.ACMult
public import Revision.ACWord

/-! A constant exponent contributes one fixed L∞ multiplier; the lemma works for empty lists too. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock
namespace Word
variable {Z : Process}
theorem split (w : Word Z) :
    ∃ f : Signal Z, ∀ n, raw w n = f.pair (raw (clean w) n) := by
  induction w with
  | nil =>
    exact ⟨Signal.const Z 1,fun _ => by apply Signal.ext; intro y; exact (one_mul _).symm⟩
  | cons l w ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hz : l.1.natDegree = 0
    · have he : clean (l :: w) = clean w := by simp [clean,hz]
      refine ⟨(l.2.turn (l.1.eval 0)).pair f,fun n => ?_⟩
      rw [he]
      apply Signal.ext; intro y
      have ev : l.1.eval n = l.1.eval 0 := by
        rw [eq_C_of_natDegree_eq_zero hz,eval_C,eval_C]
      rw [raw_cons,hf,ev]
      exact (mul_assoc _ _ _).symm
    have he : clean (l :: w) = l :: clean w := by simp [clean,hz]
    refine ⟨f,fun n => ?_⟩
    rw [he]
    apply Signal.ext; intro y
    rw [raw_cons,hf]
    change _ * (f y * _) = f y * raw (l :: clean w) n y
    rw [raw_cons,mul_left_comm]

theorem multiplier (w : Word Z) : Read (x (clean w)) (x w) := by
  obtain ⟨f,hf⟩ := split w
  exact ⟨f.mult,fun n => by rw [x,x,hf,Signal.mult_vec]⟩
end Word
end Clock

end Katznelson.Lifting.Averaging
end
