module
public import Katznelson.AbelianHits

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

open NilBohr.NilSystems
open scoped Topology Manifold ContDiff IsMulCommutative

theorem bohr_point {R : Set ℕ} (h : Bohr R) : PointTest 1 R := by
  intro M hc x U ho hx
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : IsMulCommutative M.G := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp
    (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hc)
  let Z := M.G ⧸ M.Γ
  let f : Additive Z → Z := fun y => y.toMul*x
  have hf : Continuous f :=
    (show Continuous (fun y : Additive Z => y.toMul) from continuous_id).mul continuous_const
  let a : Z := M.g
  have hz : (0:Additive Z) ∈ f ⁻¹' U := by
    change (1:Z)*x ∈ U
    rwa [one_mul]
  obtain ⟨n,hn,hp,hh⟩ := compact_hits h (Additive.ofMul a) (ho.preimage hf) hz
  refine ⟨n,hn,hp,?_⟩
  change (n • Additive.ofMul a).toMul*x ∈ U at hh
  rw [toMul_nsmul] at hh
  change ((QuotientGroup.mk' M.Γ) M.g)^n*x ∈ U at hh
  rw [← map_pow] at hh
  exact hh

end Katznelson.Steps
end
