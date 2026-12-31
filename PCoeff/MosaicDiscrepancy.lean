module

public import PCoeff.MosaicTotal
public import PCoeff.MosaicSame
public import PCoeff.MosaicExcept

/-! # Discrepancy controls the number of complete periods -/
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


theorem cost_bound (hz : ∀ j, |z j| ≤ C) (hw : z w = 0) (u : List (Fin k)) :
    |cost z u| ≤ visits w u * C := by
  induction u with
  | nil => simp [cost,dotProduct,vector,PMix.Rauzy.visits,visits]
  | cons j u ih =>
    rw [visits,show j::u = [j]++u from rfl,cost_add,cost_one]
    by_cases he : j = w
    · rw [ite_eq_left he,he,hw,zero_add]
      exact ih
    rw [ite_eq_right he,Nat.cast_succ,add_mul,one_mul,add_comm _ C]
    exact (abs_add_le ..).trans (add_le_add (hz j) ih)

theorem discrepancy (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (hc : 0 ≤ C) (hz : ∀ j, |height p τ j| ≤ C)
    (hw : height p τ w = 0) (hu : height p (vector u - v) = 0)
    (hm : m * period p w x + max s 0 ≤ ∑ i, x i) :
    m * |visits w u * (height p τ ⬝ᵥ x) - cost (height p τ) u * period p w x| ≤
      2 * (visits w u * C) * share (good p x v s)ᶜ (base x) := by
  let G := (fun t ↦ t + max s 0) ⁻¹' good p x v s
  have hg : MeasurableSet G := (meas_good _ _ _ _).preimage (by fun_prop)
  have he := except (scan_meas _ _ _ _ _) (scan_abs h.ok hx hc hz w (visits w u))
    (cost_bound hz hw u) hg (fun _ ht ↦ same_scan h hx hd hw hu ht)
    (mul_nonneg (Nat.cast_nonneg m) hd.le)
  rw [scan_total h hx hd hc hz hw] at he
  have ht : share Gᶜ (Ico 0 (m * period p w x)) ≤ share (good p x v s)ᶜ (base x) := by
    rw [← translate (F := (good p x v s)ᶜ) (c := max s 0) (fun _ _ ↦ Iff.rfl)]
    apply measureReal_mono _ (measure_ne_top_of_subset Set.inter_subset_right (by simp [base]))
    exact fun _ hh ↦ ⟨hh.1,(by simp : 0 ≤ 0 + max s 0).trans hh.2.1,hh.2.2.trans_le hm⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul,mul_sub,
    mul_comm (cost _ _),← mul_assoc _ _ (cost _ _)]
  exact he.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end Mosaic

end PMix.Fixed
