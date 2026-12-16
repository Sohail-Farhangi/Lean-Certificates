module
public import Katznelson.Item
public import Katznelson.NearZero
public import Katznelson.TorusRotation

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open FiniteRotation
variable (B : Test) {P m : ℕ} {δ : ℝ} (A : OpenRotation m (Module.finrank ℝ B.M.E) δ)
  {θ : NilBohr.Alweiss.Torus A.N}

theorem meets (hP : 0 < P) (hθ : Free θ) (x : B.K) :
    ∃ t : ℕ, 2 ≤ t ∧ (B.q * (P*t)) • θ ∈ A.O ∧ B.hit x (P*t) := by
  obtain ⟨L,hL,h⟩ := vertical_directions B.M (B.a x ^ P) (origin B.M)
    (hθ.mul (Nat.mul_pos B.pos hP))
  obtain ⟨u,hu,he⟩ := A.hit L hL
  obtain ⟨ho,hm⟩ := balls B.M B.radius
  obtain ⟨_,⟨hy,hz⟩,n,rfl⟩ := mem_closure_iff.mp (h u hu 2) _ (ho.prod A.op) ⟨hm,he⟩
  refine ⟨n+2,by omega,?_,?_⟩
  · rw [← Nat.mul_assoc, Nat.mul_comm (B.q * P),mul_smul]
    exact hz
  change (↑((B.a x ^ P) ^ (n+2) * 1) : B.M.G ⧸ B.M.Γ) ∈ ball B.M B.η at hy
  rw [mul_one,← pow_mul] at hy
  exact hy

end Katznelson.Flag
end
