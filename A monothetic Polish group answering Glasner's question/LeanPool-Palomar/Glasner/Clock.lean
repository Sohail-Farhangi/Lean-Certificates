module
public import Glasner.Signal

/-! The fast scalar character and the slowly varying interpolant.
The slow factor supplies exactly one turn at every selected signed time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

variable {T b d : ℕ} {δ η : ℝ}

theorem slow_lift (V : Signal T b d δ η) :
    ∃ u : Torus → Spin, Continuous u ∧ ∀ x : ℝ, u (x : Torus) = V.z (V.N * x) := by
  let f (x : ℝ) := V.z (V.N * x)
  have hp : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [mul_add,mul_one,V.per]
  refine ⟨hp.lift,?_,hp.lift_coe⟩
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff]
  exact V.cont.comp (continuous_const.mul continuous_id)

theorem clock (V : Signal T b d δ η) (hb : 2 ≤ b) (hbT : b ∣ T) :
    ∃ H : Torus → Spin, Continuous H ∧
      (∀ t : ℤ, |(t:ℝ)| ≤ T → ∀ x : Torus,
        dist (H (t • root V.N + x)) (twist b t * H x) < δ) ∧
      (∀ t ∈ V.S, ∀ x : Torus, dist (H (t • root V.N + x)) (twist b 1 * H x) < δ) := by
  obtain ⟨u,hu,he⟩ := slow_lift V
  obtain ⟨k,hk⟩ := dvd_trans hbT V.divides
  have hN := V.pos
  have hb' : 0 < b := by omega
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hN : 0 < b*k)
  have hc : k • root V.N = root b := by rw [hk,Sphere.root_link hb' hk']
  let H (x : Torus) := rot (k • x) * u x
  have step (t : ℤ) (x : ℝ) : H (t • root V.N + (x:Torus)) =
      twist b t * (rot (k • (x:Torus)) * V.z (V.N * x + t)) := by
    unfold H
    rw [smul_add,smul_comm k t,hc,rot_add,mul_assoc]
    congr 2
    rw [root,← AddCircle.coe_zsmul,← AddCircle.coe_add,he,zsmul_eq_mul,mul_add]
    congr 1
    field_simp
    ring
  refine ⟨H,(rot_cont.comp (continuous_id.nsmul k)).mul hu,?_,?_⟩
  · intro t ht y
    obtain ⟨x,rfl⟩ := Spacer.lift y
    rw [step]
    unfold H
    rw [he,spin_left,spin_left]
    exact V.slow _ t ht
  intro t ht y
  obtain ⟨x,rfl⟩ := Spacer.lift y
  obtain ⟨a,ha⟩ := dvd_trans (show (b:ℤ) ∣ T by exact_mod_cast hbT) (V.legal t ht).2.1
  have hzero : twist b t = 1 := by
    rw [twist,ha,mul_comm,mul_smul,natCast_zsmul,root_order hb',smul_zero,rot_zero]
  rw [step,hzero,one_mul]
  unfold H
  rw [he,twist_one,← mul_assoc,← rot_add,
    add_comm (root b),rot_add,mul_assoc,spin_left]
  exact V.act _ t ht

end Katznelson.Glasner
end
