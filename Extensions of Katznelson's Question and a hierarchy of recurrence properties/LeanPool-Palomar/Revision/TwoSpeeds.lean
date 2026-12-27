module
public import Revision.Accuracy
public import Revision.Speeds

/-! Uniform finite shifts. The chosen sampling grid is constant on each orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem two_speeds (L : Finset C(Spin,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (a : Spin → Spin) (s : Spin → Fin m → Torus), 0 < m ∧ Continuous a ∧
      (∃ B : ℕ, 0 < B ∧ ∀ z j, ∃ l : ℕ, s z j = l • root B) ∧
      (∀ z j u, s (rot u * z) j = s z j) ∧
      ∀ F ∈ L, ∀ z w : Spin,
        |mean (fun i => F (w * a (rot (s z i) * z))) - ∫ y, F y ∂law| ≤ ε := by
  obtain ⟨δ,hδ,hf⟩ := precision L he
  obtain ⟨m,r,hm,hr,h0,hc⟩ := cylinder hδ hδ
  have hm' : 0 < m := by omega
  obtain ⟨η,hη,hnear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hr) δ hδ
  obtain ⟨N,hN,hslow,hfast⟩ := choose_speed hm' hη
  obtain ⟨a,ha,ha'⟩ := sampler hr h0 N
  let s (z : Spin) : Fin m → Torus := if ‖w z‖^2 ≤ 1/2 then grid else short N
  refine ⟨m,a,s,hm',ha,?_,?_,?_⟩
  · refine ⟨m*N,by positivity,fun z i => ?_⟩
    unfold s
    split
    · exact ⟨i.val*N,by rw [grid,mul_smul,root_link hm' hN]⟩
    exact ⟨i.val,rfl⟩
  · intro z j u
    simp [s,w_rot,ch_norm]
  intro F hF z v
  obtain ⟨x,rfl⟩ := flatten_onto z
  have hw : ‖w (flatten x)‖^2 = x.1.val := by
    change ‖ray x.1.val x.2.2‖^2 = _
    rw [ray_norm,Real.sq_sqrt x.1.property.1]
  by_cases h : x.1.val ≤ 1/2
  · apply precision_mean hm' (hf F hF) he (hc x.2.1) v (r (dial x.1.val,N • x.2.2))
    intro i
    rw [← flatten_shift,ha']
    simp only [s,hw,ite_eq_left h,blend,shiftPhase,dial_high (show 1/2 ≤ 1-x.1.val by linarith),
      smul_add,hslow,zero_add,mul_assoc]
    rw [grid,add_comm _ x.2.1,dist_self]
    exact hδ.le
  apply precision_mean hm' (hf F hF) he (hc (N • x.2.2)) (v*r (dial (1-x.1.val),x.2.1)) 1
  intro i
  rw [← flatten_shift,ha']
  simp only [s,hw,ite_eq_right h,blend,shiftPhase,dial_high (le_of_not_ge h),smul_add,short_eq hm' hN,
    grid,mul_one,mul_assoc]
  rw [add_comm _ (N • x.2.2),FiniteRotation.spin_left,FiniteRotation.spin_right]
  apply le_of_lt
  apply hnear
  rw [Prod.dist_eq,dist_self,dist_eq_norm,add_sub_cancel_right]
  exact max_lt hη (hfast i)

end Katznelson.Sampler
end
