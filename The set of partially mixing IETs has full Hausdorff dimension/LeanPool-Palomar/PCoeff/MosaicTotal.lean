module

public import PCoeff.MosaicMean

/-! # Integration over multiple periods -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem copy_mean (f : ℝ → ℝ) (d c : ℝ) :
    (∫ t in Ico c (d+c), f t) = ∫ t in Ico 0 d, f (t+c) := by
  have h := setIntegral_map_equiv (μ := volume) (MeasurableEquiv.addRight c) f (Ico c (d+c))
  change (∫ t in Ico c (d+c), f t ∂volume.map (fun t ↦ t+c)) =
    ∫ t in (fun t ↦ t+c) ⁻¹' Ico c (d+c), f (t+c) at h
  rw [(measurePreserving_add_right volume c).map_eq,preimage_add_const_Ico,
    sub_self,add_sub_cancel_right] at h
  exact h

theorem scan_total (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (hc : 0 ≤ C) (hz : ∀ j, |z j| ≤ C)
    (hw : z w = 0) (n m : ℕ) :
    ∫ t in Ico 0 (m * period p w x), scan p w x z n t = m * (n * (z ⬝ᵥ x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (∫ t in Ico 0 (period p w x), scan p w x z n (t+m*period p w x)) =
        ∫ t in Ico 0 (period p w x), scan p w x z n t := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      cases n with
      | zero => rfl
      | succ n => simp only [scan,phase_add hd ht.1]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ (period p w x),
      splitIntegral (scan_meas _ _ _ _ _) (scan_abs h.ok hx hc hz w n)
        (mul_nonneg (Nat.cast_nonneg m) hd.le) (le_add_of_nonneg_left hd.le),
      ih,copy_mean,he,scan_mean h hx hd hc hz hw,add_mul,one_mul]

end Mosaic

end PMix.Fixed
