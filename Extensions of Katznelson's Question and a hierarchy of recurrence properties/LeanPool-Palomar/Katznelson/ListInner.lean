module
public import Katznelson.ListE

/-! Uniform comparison at interior low positions. It is crucial to average over the same d for all times of each individual test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

variable {f : Stream V → ℝ} {B : ℝ}

def spread (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  variation f t + 2*B*rate t

theorem inner (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (Y : Panel A t) (he : U.header P h = Y.header P h)
    {j : ℤ} (hj : interior A t j) :
    |U.sample P h f j - Y.sample P h f j| ≤ spread f B t := by
  obtain ⟨σ,hσ⟩ := U.compare P h Y he
  rw [U.express,Y.express,← E_sub]
  apply E_bound
  intro s
  rw [← E_sub]
  apply E_bound
  intro e
  rw [← E_move σ (fun x => f (Y.drawAt P h s e j x))]
  exact across (hσ s e j hj) (fun _ => hb _) (fun _ => hb _)
    (osc_pos f hf t) (fun _ h => change_bound f hf h)

theorem sample_le (hb : ∀ x, |f x| ≤ B) (j : ℤ) : |U.sample P h f j| ≤ B :=
  E_bound (fun _ => hb _)

theorem spread_pos (hf : Continuous f) (hb : 0 ≤ B) (t : ℕ) :
    0 ≤ spread f B t := by
  unfold spread rate
  have := osc_pos f hf t
  positivity

theorem spread_zero (hf : Continuous f) : Tendsto (spread f B) atTop (𝓝 0) := by
  unfold spread rate
  simpa using (osc_zero hf).add
    (tendsto_const_nhds (x:=2*B) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat)

end Panel

end Katznelson.Refresh
end
