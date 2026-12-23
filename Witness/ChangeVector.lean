module
public import Witness.Strong
/-! Approximate scalar returns survive a converging change of test vector. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Rep H} {x y : H} {z : ℂ}

theorem change_vec (U : Rep H) (g : ZZ) (x y : H) (hz : ‖z‖ = 1) :
    ‖U g y - z • y‖ ≤ 2*‖y-x‖ + ‖U g x - z • x‖ := by
  have h1 := dist_triangle (U g y) (U g x) (z • y)
  have h2 := dist_triangle (U g x) (z • x) (z • y)
  rw [(U g).isometry.dist_eq] at h1
  rw [dist_comm (z • x),dist_eq_norm (z • y),← smul_sub,norm_smul,hz] at h2
  simp only [dist_eq_norm] at h1 h2
  linarith

theorem tendsto_change {g : ℕ → ZZ} {z : ℕ → ℂ} {u : ℕ → H} {e : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0)) (hz : ∀ i, ‖z i‖ = 1)
    (h : ∀ i, ‖U (g i) x - z i • x‖ < e i) :
    Tendsto (fun i => U (g i) (u i) - z i • u i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu
  refine squeeze_zero (fun i => norm_nonneg _) (fun i =>
    (change_vec _ _ x (u i) (hz i)).trans (add_le_add_right (h i).le _)) ?_
  simpa using (hu.const_mul 2).add he
end Witness
