module
public import Katznelson.ListEdge

/-! Including the endpoints of low intervals, the panel mean is determined up to a vanishing error by its finite profile header. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

theorem interior_often : Often (rate t + rate t)
    (fun j : Pos A t => interior A t j.val) := by
  let endDist := fun i : Pos A t => (deck A).D A t - 1 - i.val
  have hin : Function.Injective endDist := by
    intro i j h
    unfold endDist at h
    exact Fin.ext (by omega)
  refine ((edge Fin.val Fin.val_injective).both (edge endDist hin)).mono ?_
  intro j hj z hz
  obtain ⟨h₁,h₂⟩ := hj
  unfold endDist at h₂
  rw [window,mem_Icc] at hz
  constructor <;> omega

def panelMean (f : Stream V → ℝ) := E (fun j : Pos A t => U.sample P h f j.val)

variable {f : Stream V → ℝ} {B : ℝ}

theorem norm_bound (hb : ∀ x, |f x| ≤ B) : |U.panelMean P h f| ≤ B :=
  E_bound (fun _ => U.sample_le P h hb _)

def err (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  spread f B t + 2*B*(rate t + rate t)

theorem discrepancy (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B)
    (Y : Panel A t) (he : U.header P h = Y.header P h) :
    |U.panelMean P h f - Y.panelMean P h f| ≤ err f B t :=
  across interior_often (fun _ => U.sample_le P h hb _) (fun _ => Y.sample_le P h hb _)
    (spread_pos hf hp t) (fun _ hj => U.inner P h hf hb Y he hj)

theorem err_zero (hf : Continuous f) : Tendsto (err f B) atTop (𝓝 0) := by
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold err
  simpa using (spread_zero (B:=B) hf).add ((tendsto_const_nhds (x:=2*B)).mul (hr.add hr))

end Panel

end Katznelson.Refresh
end
