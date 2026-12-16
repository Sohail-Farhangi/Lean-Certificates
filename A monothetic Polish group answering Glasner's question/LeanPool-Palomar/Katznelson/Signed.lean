module
public import Katznelson.GridSpan

/-! Lift a successful finite test back to a short signed integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {Q d : ℕ} {η : ℝ}

theorem torus_bound (x : ℝ) : ‖(x:Torus)‖ ≤ |x| := by
  by_cases h : |x| ≤ |(1:ℝ)| / 2
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (not_le.mp h).le

theorem center [NeZero Q] (e : ZMod Q) (ht : ‖e.val • root Q‖ < η) :
    ∃ a : ℤ, (a:ZMod Q) = e ∧ |(a:ℝ)| < η*Q := by
  have hp : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  let j := round (e.val/(Q:ℝ))
  rw [root,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div,AddCircle.norm_eq,inv_one,
    one_mul,mul_one] at ht
  refine ⟨(e.val:ℤ)-j*Q,by push_cast; simp,?_⟩
  have he := mul_lt_mul_of_pos_right ht hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne'] at he
  push_cast
  exact he

theorem nearest (hq : 0 < Q) (x : Torus) :
    ∃ y : Torus, Q • y = 0 ∧ ‖x-y‖ ≤ 1/(Q:ℝ) := by
  obtain ⟨u,rfl⟩ := Spacer.lift x
  let j := round (u*Q)
  refine ⟨j • root Q,by rw [smul_comm,root_order hq,smul_zero],?_⟩
  rw [root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div,← AddCircle.coe_sub]
  apply (torus_bound _).trans
  rw [sub_div' (by positivity : (Q:ℝ) ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ)<Q)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht : |u*(Q:ℝ) - (j:ℝ)| ≤ 1 := (abs_sub_round _).trans (by norm_num)
  simpa [mul_comm] using ht

def trials (E : Set (ZMod Q)) (η : ℝ) : Set ℤ :=
  {a | (a : ZMod Q) ∈ E ∧ |(a:ℝ)| < η*Q}

theorem test [NeZero Q] {E : Set (ZMod Q)} (h : Passes (d+1) η E) (x : Target d) :
    ∃ a ∈ trials E η, ∀ i, ‖a • x i‖ < 2*η := by
  choose y hy he using fun i => nearest (NeZero.pos Q) (x i)
  let v : Target (d+1) := Fin.cons (root Q) y
  have hv : Q • v = 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [v,root_order (NeZero.pos Q)]
    simp [v,hy]
  let g : ℤ →+ Target (d+1) := AddMonoidHom.mk' (fun n : ℤ => n • v) (fun _ _ => add_smul ..)
  let G : {g : ℤ →+ Target (d+1) // g Q = 0} :=
    ⟨g,by change (Q:ℤ) • v = 0; rw [natCast_zsmul,hv]⟩
  obtain ⟨e,he',hu⟩ := h (ZMod.lift Q G)
  have hz (b : ℤ) (hb : (b:ZMod Q) = e) (i : Fin (d+1)) : ‖b • v i‖ < η := by
    have hj := (norm_le_pi_norm _ i).trans_lt hu
    rw [← hb,ZMod.lift_coe] at hj
    exact hj
  have heq : ((e.val:ℤ) : ZMod Q) = e := by simp
  obtain ⟨a,ha,hb⟩ := center e (η := η) (by simpa only [v,Fin.cons_zero,natCast_zsmul] using hz _ heq 0)
  refine ⟨a,⟨by rw [ha]; exact he',hb⟩,fun i => ?_⟩
  have ht : ‖a • y i‖ < η := by simpa [v] using hz a ha i.succ
  have hk : ‖a • (x i-y i)‖ < η := by
    apply (norm_zsmul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)).trans_lt
    rw [mul_one_div,div_lt_iff₀ (by exact_mod_cast NeZero.pos Q : (0:ℝ)<Q)]
    rwa [Int.norm_eq_abs]
  rw [smul_sub] at hk
  have := norm_le_norm_sub_add (a • x i) (a • y i)
  linarith

end Katznelson.Tower
end
