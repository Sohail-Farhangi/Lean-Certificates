module
public import Katznelson.ListPredict

/-! Within each panel the predictor subtracted at the center of the test is exactly constant. -/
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

theorem residual_small (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) :
    |U.panelMean P h (residual P h f t)| ≤ err f B t := by
  let c := guess P h f t (U.header P h)
  have he (j : Pos A t) (d : DSlot A t) :
      residual P h f t (U.lineAt P h d.val j.val) = f (U.lineAt P h d.val j.val) - c := by
    have hd : Valid A t d.val := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr d.isLt⟩
    have hj : Inside A t j.val := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩
    rw [residual,predict,U.response_at P h hd hj]
  have hh (j : Pos A t) :
      U.sample P h (residual P h f t) j.val = U.sample P h f j.val - c := by
    unfold sample
    simp only [he,E_sub,E_const]
  rw [panelMean]
  simp only [hh,E_sub,E_const]
  exact U.predict_close P h hf hb hp

end Panel

end Katznelson.Refresh
end
