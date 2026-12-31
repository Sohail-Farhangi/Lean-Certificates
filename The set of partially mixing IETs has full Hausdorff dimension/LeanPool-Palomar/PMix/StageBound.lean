module

public import PMix.Stage

/-! # Comparable width, height and overlap in nested reversals -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy Matrix Set
open scoped Matrix
namespace PMix.Reversal.Stage

variable {n : ℕ} {δ σ C : ℝ} {x h g : Row (n+2)} {U : Stage x h σ} {V : Stage x g σ}

theorem mass_column (U : Stage x h σ) (hx : Normalized x) (hd : Direction δ h)
    (hs : 0 < σ) (i : Fin (n+2)) : σ ≤ total h * U.width i := by
  apply le_trans (le_mul_of_one_le_right hs.le (U.area_le hx hd))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (U.inside i) hd.pos.le

theorem fits (U : Stage x h σ) (V : Stage x g σ) (hx : Normalized x)
    (hd : Direction δ h) (hd' : Direction δ g) (hs : 0 < σ)
    (hl : total h ≤ σ * (δ * total g)) :
    base V.width ⊆ piece (reversal (n+1)).top U.width 0 := by
  rw [reversal_piece,src,show PMix.cut 1 U.width 0 = 0 by simp [PMix.cut],zero_add]
  apply Ico_subset_Ico le_rfl
  change total V.width ≤ U.width 0
  apply le_of_mul_le_mul_left _ hd.pos
  apply le_trans _ (U.mass_column hx hd hs 0)
  apply (mul_le_mul_of_nonneg_right hl
    ((V.positive 0).le.trans (V.le_total 0))).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right hs.le (V.le_area hx hd')

theorem mass_pair (V : Stage x g σ) (hx : Normalized x) (hd : Direction δ h)
    (hd' : Direction δ g) (hδ : 0 < δ) (hs : 0 < σ)
    (hC : 0 < C) (hu : total g ≤ C * total h) (i j : Fin (n+2)) :
    δ * σ / C ≤ h i * V.width j := by
  rw [div_le_iff₀ hC]
  have hf := mul_le_mul_of_nonneg_left (V.mass_column hx hd' hs j) hδ.le
  apply hf.trans
  have hv := mul_le_mul_of_nonneg_right hu (V.positive j).le
  apply (mul_le_mul_of_nonneg_left hv hδ.le).trans
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hd.spread i) (V.positive j).le) hC.le]

theorem stage_return (U : Stage x h σ) (V : Stage x g σ) (hx : Normalized x)
    (hd : Direction δ h) (hd' : Direction δ g) (hδ : 0 < δ) (hs : 0 < σ)
    (hC : 0 < C) (hl : total h ≤ σ * (δ * total g)) (hu : total g ≤ C * total h)
    {e : ℝ} (he : total U.width ≤ e) (j : Fin (n+2)) :
    δ * σ / C ≤ μ.real (nearSet (exchange (evenOrder n) x) (itinerary V.word j).length e) := by
  have hm := U.path.nested_mass (even_valid _) U.cut V.path V.cut
    (U.fits V hx hd hd' hs hl) hx.2 ((U.le_total 0).trans he) j
  rw [U.length,even_iet] at hm
  exact (V.mass_pair hx hd hd' hδ hs hC hu 0 j).trans hm

end PMix.Reversal.Stage
