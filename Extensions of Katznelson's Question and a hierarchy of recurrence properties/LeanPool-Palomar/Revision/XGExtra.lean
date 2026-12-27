module
public import Revision.XGCircle

/-! Joined vertical directions lose at most one dimension per auxiliary frequency. No genericity is imposed on those frequencies. -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss
open scoped Topology Manifold ContDiff
open FiniteRotation Spin
variable {N d : ℕ} {θ : NilBohr.Alweiss.Torus N}

theorem tower_more {j : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X ≃ₜ X} (ht : CircleTower d _ T) (x : X) (hθ : Free θ)
    (β : Fin j → UnitAddCircle) {ε : ℝ} (he : 0 < ε) :
    ∃ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ d+j ∧
      ∀ u ∈ L, ∀ U : Set X, IsOpen U → x ∈ U →
      ∀ V : Set (NilBohr.Alweiss.Torus N), IsOpen V → (fun i => (u i : UnitAddCircle)) ∈ V →
      ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ T^[n] x ∈ U ∧ n • θ ∈ V ∧ ∀ i, ‖n • β i‖ < ε := by
  induction j generalizing d X with
  | zero =>
    obtain ⟨L,hl,h⟩ := ht.vertical x hθ
    refine ⟨L,hl,fun u hu U ho hx V hv hh k => ?_⟩
    obtain ⟨n,hn,hm,hw⟩ := h u hu _ (ho.prod hv) ⟨hx,hh⟩ k
    exact ⟨n,hn,hm,hw,fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨L,hl,h⟩ := ih (extra ht (β 0)) (x,0) (fun i => β i.succ)
    refine ⟨L,hl.trans (by omega),fun u hu U ho hx V hv hh k => ?_⟩
    have h0 : (0 : UnitAddCircle) ∈ {z | ‖z‖ < ε} := by simpa
    obtain ⟨n,hn,hm,hw,hb⟩ := h u hu _ (ho.prod (isOpen_lt continuous_norm continuous_const))
      ⟨hx,h0⟩ V hv hh k
    rw [extra_iterate] at hm
    exact ⟨n,hn,hm.1,hw,fun i => Fin.cases hm.2 hb i⟩


end Katznelson.Flag
end
