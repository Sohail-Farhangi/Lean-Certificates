module
public import Revision.TGauge
public import Revision.TShift

/-! Realizing a prescribed central translation at a trial point of the Baire space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

theorem stage (i : Fin n) (d : Token) :
    ∃ ψ : Motion (X n), Tri ψ 0 ∧ ∀ b : ℕ, ∀ x : X n,
    (((chart ψ).1 ^ b).home x).2 i = sign d ^ b * x.2 i := by
  obtain ⟨m,hm,h⟩ := finite_order d
  let v : ℤ → Fiber n := fun a => single i (sign d ^ a)
  have hv : Periodic v m := by
    intro a
    simp only [v,zpow_add,zpow_natCast,h,mul_one]
  let u := drum.lift m v
  have hu : Continuous u := drum.lift_cont _ _
  refine ⟨gauge hu,gauge_tri hu,fun b x => ?_⟩
  obtain ⟨x,rfl⟩ := (gauge hu).home.surjective x
  change ((tilt (gauge hu) (D n) ^ b).home _).2 i = _
  rw [← tilt_pow,tilt_at,D_pow,drift_apply,gauge_apply,gauge_apply]
  simp only [Pi.mul_apply]
  unfold u
  rw [read_word (by omega : 0 < m) hv]
  simp only [Periods.lift,v,single_same,zpow_add,zpow_natCast]
  rw [← mul_assoc,← pow_add,← pow_add,add_comm]

end Katznelson.Stack.Clock
end
