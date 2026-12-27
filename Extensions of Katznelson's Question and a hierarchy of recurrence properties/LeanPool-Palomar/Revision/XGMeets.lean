module
public import Revision.XGExtra

/-! Joint late return in the nilmanifold and the entire list of circle coordinates, with control of the additional open rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss
open scoped Topology Manifold ContDiff
open FiniteRotation Spin
variable (B : Test) {P m j : ℕ} {δ : ℝ} (A : OpenRotation m (Module.finrank ℝ B.M.E+j) δ)
  {θ : NilBohr.Alweiss.Torus A.N}

theorem joint_meets (hP : 0 < P) (hθ : Free θ) (x : B.K) (β : Fin j → UnitAddCircle)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℕ, 2 ≤ t ∧ (B.q * (P*t)) • θ ∈ A.O ∧ B.hit x (P*t) ∧
      ∀ i, ‖(B.q * (P*t)) • β i‖ < ε := by
  let v := B.a x ^ P
  let : IsTopologicalGroup B.M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, B.M.E) ∞
  obtain ⟨q,hq,D,w,T,hw,hT,h⟩ := affine_model B.M ((1:B.M.G)⁻¹*v*1)
  let r := B.q*P*q
  have hr : 0 < r := Nat.mul_pos (Nat.mul_pos B.pos hP) hq
  obtain ⟨L,hL,hv⟩ := tower_more h (↑(1:D.G)) (hθ.mul hr) (fun i => r • β i) he
  obtain ⟨u,hu,hO⟩ := A.hit L (hL.trans (Nat.add_le_add_right D.rank _))
  obtain ⟨ho,hm⟩ := balls B.M B.radius
  have h0 : D.down (↑(1:D.G)) = origin B.M := by
    change (↑(D.p 1) : B.M.G ⧸ B.M.Γ) = _
    rw [map_one]
    rfl
  obtain ⟨n,hn,hy,hz,hs⟩ := hv _ hu _ (ho.preimage D.down_cont)
    (by rwa [Set.mem_preimage,h0]) _ A.op hO 2
  have heq : B.q * (P*(q*n)) = n*r := by unfold r; ring
  refine ⟨q*n,hn.trans (Nat.le_mul_of_pos_left _ hq),?_,?_,?_⟩
  · rwa [heq,mul_smul]
  · rw [Set.mem_preimage,D.orbit_lift hT] at hy
    have hc := D.orbit_down 1 v hw n
    rw [one_smul,mul_one] at hc
    rw [hc] at hy
    unfold Test.hit
    rwa [pow_mul]
  intro i
  rw [heq,mul_smul]
  exact hs i


end Katznelson.Flag
end
