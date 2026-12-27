module
public import Revision.YDDiff

/-! Bivariate encoding of the changes p(kn)−p(0) at finitely many dilations k. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
def tune : R →+* Poly :=
  eval₂RingHom (C.comp C) (X * C X)

theorem tune_eval (p : R) (n : ℤ) (k : ℕ) :
    ((tune p).eval (atN k)).eval n = p.eval (k*n) := by
  have h : (evalRingHom n).comp ((evalRingHom (atN k)).comp tune) = evalRingHom ((k:ℤ)*n) := by
    ext
    all_goals simp [tune,atN]
    exact mul_comm _ _
  exact DFunLike.congr_fun h p

theorem tune_change (p : R) (n : ℤ) (k : ℕ) :
    (d (tune p) k).eval n = p.eval (k*n) - p.eval 0 := by
  unfold d
  rw [eval_sub,tune_eval]
  have hz := tune_eval p n 0
  simp only [atN,Nat.cast_zero,zero_mul] at hz
  rw [hz]

end Katznelson.Lifting.Averaging.FinitePattern
end
