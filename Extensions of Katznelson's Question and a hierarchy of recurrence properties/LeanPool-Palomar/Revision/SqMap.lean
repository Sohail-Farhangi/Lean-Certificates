module
public import Revision.SqSeries
public import Revision.SqInduct

/-! The actual skew homeomorphism. Every positive square hits the prescribed half-turn. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


variable {a : Plane} (R : Run a)

def Run.skew : Plane ≃ₜ Plane where
  toFun p := (p.1+a.1,p.2+a.2 + (R.cob p.1 : Torus))
  invFun q := (q.1-a.1,q.2 - (R.cob (q.1-a.1) : Torus) - a.2)
  left_inv p := by simp
  right_inv q := by simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    ((continuous_snd.add continuous_const).add ((AddCircle.continuous_mk' _).comp
      (R.cont.comp continuous_fst)))
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    ((continuous_snd.sub ((AddCircle.continuous_mk' _).comp
      (R.cont.comp (continuous_fst.sub continuous_const)))).sub continuous_const)

theorem Run.position (n : ℕ) :
    (R.skew : Plane → Plane)^[n] (0,0) =
    (n • a.1,n • a.2 + (R.transfer (n • a.1) : Torus)) := by
  induction n with
  | zero => simp [transfer,R.zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change (n • a.1 + a.1,n • a.2 + (R.transfer (n • a.1) : Torus) +
      a.2 + (R.cob (n • a.1) : Torus)) = _
    rw [R.on_orbit,AddCircle.coe_sub,succ_nsmul,succ_nsmul]
    exact Prod.ext rfl (by dsimp; abel)

theorem Run.squares {n : ℕ} (hn : 0 < n) :
    (R.skew : Plane → Plane)^[n^2] (0,0) = (n^2 • a.1,halfTurn) := by
  rw [R.position]
  exact Prod.ext rfl (R.limit_value hn (R.all _))

end Katznelson.Square
end
