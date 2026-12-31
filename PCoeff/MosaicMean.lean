module

public import PCoeff.MosaicSmallMean
public import PCoeff.MosaicScanPath

/-! # Mean of a fixed number of small visits -/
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


theorem scan_mean (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (hc : 0 ≤ C) (hz : ∀ j, |z j| ≤ C)
    (hw : z w = 0) (n : ℕ) :
    ∫ t in Ico 0 (period p w x), scan p w x z n t = n * (z ⬝ᵥ x) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have hf := scan_meas p w x z n
    have hb := scan_abs h.ok hx hc hz w n
    have hi := small_invariant h hx hf hb (fun _ ht ↦ scan_const h hx hd ht z n)
    have hg := integrable (f := fun t ↦ scan p w x z n (p.iet x t))
      (hf.comp (measurable_iet p x)) (fun t ↦ hb _) 0 (period p w x)
    have he : (∫ t in Ico 0 (period p w x), scan p w x z (n+1) t) =
        ∫ t in Ico 0 (period p w x), mark p x z t + scan p w x z n (p.iet x t) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      rw [scan,phase_small ht]
    rw [he,integral_add (integrable (mark_meas _ _ _) (mark_bound h.ok hx hc hz) _ _) hg,
      mark_integral h hx hw,hi,ih,Nat.cast_succ]
    ring

end Mosaic

end PMix.Fixed
