module
public import Revision.Speeds
public import Katznelson.NilWord

/-! Reading the periodic real word at all angles simultaneously. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem period_lift {f : ℝ → Spin} (hc : Continuous f) (hp : Function.Periodic f 1) :
    ∃ F : Torus → Spin, Continuous F ∧ ∀ x : ℝ, F x = f x := by
  refine ⟨AddCircle.liftIco 1 0 f,AddCircle.liftIco_continuous
    (hp 0).symm hc.continuousOn,fun x => ?_⟩
  let y : ℝ := (AddCircle.equivIco 1 0 (x:Torus)).val
  change f y = f x
  have hy : (y : Torus) = x := AddCircle.coe_equivIco
  have he : ((y-x:ℝ):Torus) = 0 := by rw [AddCircle.coe_sub,hy,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul] at hn
  have hv := hp.int_mul n x
  rwa [hn,add_sub_cancel] at hv

open Tower FiniteRotation
variable {T b k : ℕ} {δ ε : ℝ} (W : RealWord T b k δ ε)

theorem read_signal :
    ∃ F : Torus → Spin, Continuous F ∧ ∀ x : ℝ, F x = W.z (W.N*x) := by
  refine period_lift (W.cont.comp (continuous_const.mul continuous_id)) ?_
  intro x
  dsimp only
  rw [mul_add,mul_one,W.per _]

theorem read_shift {F : Torus → Spin} (hF : ∀ x : ℝ, F x = W.z (W.N*x))
    (t : ℕ) (u : ℝ) :
    F (t • root W.N + (u:Torus)) = W.z (W.N*u + t) := by
  have hn := W.pos
  rw [root,← AddCircle.coe_nsmul,nsmul_eq_mul,← AddCircle.coe_add,hF]
  congr 1
  field_simp
  ring

end Katznelson.Sampler
end
