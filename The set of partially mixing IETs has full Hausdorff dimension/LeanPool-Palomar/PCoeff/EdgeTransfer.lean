module

public import PCoeff.EdgeDifference

/-! # Accounting for all endpoint crossings in a Rauzy move -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}


theorem transfer (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser)
    (hf : Cuts p q e z τ) (hg : MeasurableSet G) (hz : z ∈ cone p) :
    weight p x z G - weight q y τ G =
      |τ e.winner| * (share G (off e x y) - share G (moved q e y)) := by
  have hw' := win_tally h hw hg
  have hl' := lose_difference h hw he hg
  unfold weight
  cases hs : e.side with
  | top =>
    have ha : Suspend.up q τ = Suspend.up p z := by
      funext i
      simp [(flag_step hf i).1,hs]
    have hb := hl' (dn p z) (dn q τ) (height p z e.winner)
      (fun i ↦ by simp [(flag_step hf i).2,hs])
    have hc := hw' (Suspend.up p z)
    rw [ha]
    simp only [hs,Rows.winning,Rows.losing,height_eq] at hb hc
    have hw := hf.win_tail
    have hl := hf.lose_tail
    simp only [hs,Rows.winning,Rows.losing] at hw hl
    have h₀ := hz.1 e.winner
    have h₁ := hz.2 e.loser
    simp only [Suspend.up,dn] at h₀ h₁ hb hc
    rw [abs_of_nonpos (by linarith only [hw,hl,h₀,h₁] : τ e.winner ≤ 0)]
    linear_combination hc + hb +
      (share G (off e x y) - share G (moved q e y)) * (hw - hl)
  | bottom =>
    have ha : dn q τ = dn p z := by
      funext i
      simp [(flag_step hf i).2,hs]
    have hb := hl' (Suspend.up p z) (Suspend.up q τ) (height p z e.winner)
      (fun i ↦ by simp [(flag_step hf i).1,hs])
    have hc := hw' (dn p z)
    rw [ha]
    simp only [hs,Rows.winning,Rows.losing,height_eq] at hb hc
    have hw := hf.win_tail
    have hl := hf.lose_tail
    simp only [hs,Rows.winning,Rows.losing] at hw hl
    have h₀ := hz.2 e.winner
    have h₁ := hz.1 e.loser
    simp only [Suspend.up,dn] at h₀ h₁ hb hc
    rw [abs_of_nonneg (by linarith only [hw,hl,h₀,h₁] : 0 ≤ τ e.winner)]
    linear_combination hc + hb +
      (share G (off e x y) - share G (moved q e y)) * (hl - hw)

end Edge
end PMix.Fixed
