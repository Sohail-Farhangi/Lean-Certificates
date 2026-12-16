module
public import Katznelson.NilGeometry
public import Katznelson.OneStep

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open NilBohr.NilSystems
open scoped Topology Manifold ContDiff

theorem nil_point {R : Set ℕ} (h : NilReturns R) (s : ℕ) : PointTest s R := by
  intro M _ x U ho hx
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let T : (M.G ⧸ M.Γ) ≃ₜ (M.G ⧸ M.Γ) :=
    Homeomorph.smul M.g
  obtain ⟨n,⟨hn,hx'⟩,hp⟩ := (h _ T ⟨M,Homeomorph.refl _,fun _ => rfl⟩ x U ho hx).exists_gt 0
  have he (n : ℕ) : T^[n] x = M.g^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,pow_succ',mul_smul];rfl
  exact ⟨n,hn,hp,by rw [← he];exact hx'⟩

end Katznelson.Steps
end
