module

public import PCoeff.EdgeLose

/-! # Elementary balance of the endpoint weights -/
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


theorem weight_step (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser)
    (hf : Cuts p q e z τ) (hg : MeasurableSet G)
    (hm : share G (off e x y) = share G (moved q e y)) :
    weight p x z G = weight q y τ G := by
  have hw' := win_tally h hw hg
  have hl' := lose_tally h hw he hg hm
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
    linarith only [hb,hc]
  | bottom =>
    have ha : dn q τ = dn p z := by
      funext i
      simp [(flag_step hf i).2,hs]
    have hb := hl' (Suspend.up p z) (Suspend.up q τ) (height p z e.winner)
      (fun i ↦ by simp [(flag_step hf i).1,hs])
    have hc := hw' (dn p z)
    rw [ha]
    simp only [hs,Rows.winning,Rows.losing,height_eq] at hb hc
    linarith only [hb,hc]

end Edge

end PMix.Fixed
