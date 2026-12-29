module
public import Covers.Wind
public import Covers.Four

/-! A period-twenty trial with a short orbit at the observed coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

theorem pow_rot (i : ℕ) : rot (i • root 20) = R^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul,rot_add,ih,pow_succ,R]

theorem twice (p : C(Spin,Spin))
    (h : ∀ a : Torus, ∀ x : Spin, p (rot a * x) = rot ((9:ℕ) • a) * p x)
    (z : Spin) (i : ℕ) :
    p (p (run 20 z i)) = R^i * p (p (run 20 z 0)) := by
  have e : (9:ℕ) • (9:ℕ) • (i • root 20) = i • root 20 := by
    rw [← mul_smul,show 9*9 = 1+4*20 by decide,add_smul,one_smul,mul_smul,
      smul_comm 20 i,root_order (by decide),smul_zero,smul_zero,add_zero]
  rw [run,run,natCast_zsmul,zero_smul,Spin.rot_zero,one_mul,h,h,e,pow_rot]

def field (p : C(Spin,Spin)) (δ : ℝ) : Set Ω :=
  {x | 1 < dist (x 1) (x 0)} ∩
  (⋂ i : Fin 6, {x | dist (p (x (i.val:ℤ))) (R^i.val * p (x 0)) < δ/2})

theorem field_open (p : C(Spin,Spin)) (δ : ℝ) : IsOpen (field p δ) := by
  apply IsOpen.inter (isOpen_lt continuous_const ((continuous_apply 1).dist (continuous_apply 0)))
  apply isOpen_iInter_of_finite
  intro i
  have hc (a : ℤ) : Continuous (fun x : Ω => p (x a)) := p.continuous.comp (continuous_apply a)
  exact isOpen_lt ((hc _).dist (continuous_const.mul (hc 0))) continuous_const

theorem model {δ : ℝ} (hd : 0 < δ) :
    ∃ (p : C(Spin,Spin)) (A : Model), A.U = field p δ := by
  obtain ⟨p,h⟩ := winding 9
  have ha (z : Spin) : p ∘ run 20 z ∈ field p δ := by
    refine ⟨?_,Set.mem_iInter.mpr fun i => ?_⟩
    · change 1 < dist (p (run 20 z 1)) (p (run 20 z 0))
      rw [run,run,one_smul,zero_smul,Spin.rot_zero,one_mul,h]
      exact gap _
    change dist (p (p (run 20 z i.val))) (R^i.val * p (p (run 20 z 0))) < δ/2
    rw [twice p h,dist_self]
    positivity
  exact ⟨p,⟨20,by decide,p,field p δ,field_open _ _,ha⟩,rfl⟩

end Katznelson.ZeroCase.Clock
end
