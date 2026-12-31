module

public import PCoeff.HazardThreat
public import PCoeff.HazardPair

/-! # A logarithmic bound for the occurrence of any narrow win -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


theorem positive_mono (hx : Tall x) (E F : Set (Fin k → ℝ))
    (h : ∀ y, (∀ m, 0 < y m) → y ∈ E → y ∈ F) :
    weight x E ≤ weight x F := by
  unfold weight
  have he : cap x ∩ E ⊆ cap x ∩ F := fun y hy ↦ ⟨hy.1,h y hy.1.1 hy.2⟩
  exact mul_le_mul_of_nonneg_left (measureReal_mono he (hx.cut_finite F)) hx.prod_pos.le

theorem threat_bound (hx : Tall x) (hb : 0 ≤ B) (hd : 0 ≤ δ) (p : Rows (Fin k)) (N : ℕ) :
    weight x (threat p x B δ N) ≤ δ * B := by
  induction N generalizing p B x with
  | zero =>
    have he : threat p x B δ 0 = ∅ := by simp [threat]
    rw [he,weight,inter_empty,measureReal_empty,mul_zero]
    exact mul_nonneg hd hb
  | succ N ih =>
    refine pair_le (p:=p) hx _ (mul_nonneg hd hb) (fun _ h ↦ threat_start h) ?_
    intro e q he
    have ht := hx.after_gain e.winner e.loser
    by_cases h : bill x e ≤ B
    · refine (positive_mono ht _ (narrow e.winner e.loser δ ∪
        threat q (gain e.winner e.loser x) (B-bill x e) δ N)
        (fun _ hy hy' ↦ (threat_next he hx hy hy').2)).trans ?_
      refine (weight_union ht _ _).trans ((add_le_add (step_bound hx he hd)
        (ih ht (sub_nonneg.mpr h) q)).trans_eq ?_)
      ring
    refine (positive_mono ht _ ∅ (fun _ hy hy' ↦ (h (threat_next he hx hy hy').1).elim)).trans ?_
    rw [weight,inter_empty,measureReal_empty,mul_zero]
    exact mul_nonneg hd hb

end Hazard
end Prism
end PMix.Fixed
