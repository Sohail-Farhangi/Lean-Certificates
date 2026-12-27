module
public import Revision.TTry

/-! The open averaging conditions are dense, including in the presence of any finite list of prior targets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open CompactGrid
variable {n : ℕ}

theorem grid_generic (F : C(X n,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c in genericF n, Balanced c F ε := by
  apply perturb (balance_open ..)
  intro ψ hψ V hv K
  obtain ⟨a,ha,h⟩ := beat hv
  obtain ⟨δ,hd,hδ⟩ := Sampler.precision {watched F ψ} (half_pos he)
  obtain ⟨j,_,hj⟩ := base_window hd 1
  obtain ⟨R⟩ := tempo (G := Fiber n) (drum.pos j) (lt_min ha hd) (lt_min ha hd)
  exact ⟨_,gauge_tri (clock_cont R),h _ _ (min_le_left _ _) R,fun k _ => gauge_fixed _ k,
    seek R F ψ hψ hd he (hδ _ (mem_singleton_self _)) (min_le_right _ _) hj⟩

end Katznelson.Stack
end
