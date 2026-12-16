module
public import Katznelson.LiftOrbit
public import Katznelson.TowerFiber

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff

/-- Lemma 5.1, with the exact Lie dimension, at an arbitrary point.
The nonresonance condition is supplied by every generator. -/
theorem vertical_directions (M : Nilrotation) (v : M.G) (x : M.G ⧸ M.Γ)
    {N : ℕ} {a : NilBohr.Alweiss.Torus N} (ha : Free a) :
    ∃ L : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ Module.finrank ℝ M.E ∧
      ∀ u ∈ L, ∀ k : ℕ, (x,fun i => (u i : UnitAddCircle)) ∈
        closure (Set.range fun n : ℕ => (v^(n+k) • x,(n+k) • a)) := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨q,hq,D,w,T,hw,hT,h⟩ := affine_model M (g⁻¹*v*g)
  obtain ⟨L,hL,he⟩ := h.vertical (↑(1:D.G)) (ha.mul hq)
  refine ⟨L,hL.trans D.rank,?_⟩
  intro u hu k
  apply mem_closure_iff.mpr
  intro U hU hmem
  let f (y : D.G ⧸ D.lattice) := g • D.down y
  have hf : Continuous f := (continuous_const_smul _).comp D.down_cont
  have h1 : f (↑(1:D.G)) = (g : M.G ⧸ M.Γ) := by
    change (↑(g * D.p 1) : M.G ⧸ M.Γ) = _
    rw [map_one,mul_one]
  have h0 : (↑(1:D.G),fun i => (u i : UnitAddCircle)) ∈
      (Prod.map f (id : NilBohr.Alweiss.Torus N → NilBohr.Alweiss.Torus N)) ⁻¹' U := by
    simpa only [Set.mem_preimage,Prod.map_apply,h1,id_eq] using hmem
  obtain ⟨n,hn,hh⟩ := he _ hu _ (hU.preimage (hf.prodMap continuous_id)) h0 k
  change (g • D.down (T^[n] (↑(1:D.G))), n • q • a) ∈ U at hh
  rw [D.orbit_lift hT,D.orbit_down g v hw,← mul_smul,Nat.mul_comm n q] at hh
  have hk := hn.trans (Nat.le_mul_of_pos_left n hq)
  refine ⟨_,hh,q*n-k,?_⟩
  simp only [Nat.sub_add_cancel hk]
  rfl

theorem free_directions (M : Nilrotation) (x : M.G ⧸ M.Γ)
    {N : ℕ} {a : NilBohr.Alweiss.Torus N} (ha : Generator a) :
    ∃ L : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ Module.finrank ℝ M.E ∧
      ∀ u ∈ L, ∀ k : ℕ, (x,fun i => (u i : UnitAddCircle)) ∈
        closure (Set.range fun n : ℕ => (M.g^(n+k) • x,(n+k) • a)) :=
  vertical_directions M M.g x ha.free

end Katznelson.Flag
end
