module
public import Revision.TSample

/-! Control of the change in one step of the generator under slow sampling. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open CompactGrid
variable {n j : ℕ} {a : ℝ} (R : Tempo (G:=Fiber n) (drum.T j) a a)
def clock := drum.lift (R.m*drum.T j) R.h
theorem clock_cont : Continuous (clock R) := drum.lift_cont _ _
theorem tick (x : Base) (s : ℤ) :
    clock R (drum.point s+x) = R.h ((drum.coord (R.m*drum.T j) x).val+s) :=
  read_word (Nat.mul_pos ((show 0 < 2 by decide).trans_le R.long) (drum.pos j)) R.per x s

theorem beat {V : Set (Motion (X n))} (hv : V ∈ 𝓝 (D n)) :
    ∃ b > (0:ℝ), ∀ (j : ℕ) (a : ℝ), a ≤ b →
    ∀ R : Tempo (G:=Fiber n) (drum.T j) a a, tilt (gauge (clock_cont R)) (D n) ∈ V := by
  obtain ⟨ε,he,h⟩ := trial hv
  obtain ⟨b,hb,hb'⟩ := multiple (continuous_id (X := Fiber n)) he
  refine ⟨b,hb,fun j a ha R => h _ _ (fun x => ?_)⟩
  simp only [gauge_apply,D,drift_apply,Prod.dist_eq,max_lt_iff,dist_self,tick]
  have ht : |((1:ℤ):ℝ)| ≤ drum.T j := by
    simpa using (show (1:ℝ) ≤ drum.T j by exact_mod_cast drum.pos j)
  exact ⟨he,hb' _ _ ((R.slow _ _ ht).trans_le ha) x.2⟩

end Katznelson.Stack
end
