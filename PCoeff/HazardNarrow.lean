module

public import PCoeff.HazardCover

/-! # A cap with a small width ratio has small weighted volume -/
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


theorem cap_side (hx : Tall x) (hy : y ∈ cap x) (i : Fin k) : y i ≤ 1/x i := by
  rw [le_div_iff₀ (hx.pos _),mul_comm]
  exact (Finset.single_le_sum (f:=fun m ↦ x m * y m)
    (fun m _ ↦ (mul_pos (hx.pos m) (hy.1 m)).le) (Finset.mem_univ i)).trans hy.2

theorem narrow_bound (hx : Tall x) (i j : Fin k) (hd : 0 ≤ δ) :
    weight x (narrow i j δ) ≤ δ * (x i / x j) := by
  let r := δ * (x i / x j)
  have hr : 0 ≤ r := mul_nonneg hd (div_nonneg (hx.pos i).le (hx.pos j).le)
  have hs : cap x ∩ narrow i j δ ⊆ cover x i r := by
    intro y h m _
    refine ⟨h.1.1 m,?_⟩
    by_cases he : m = i
    · subst m
      rw [ite_eq_left rfl]
      have he : δ * (1/x j) = r/x i := by
        have hi := hx.pos i
        have hj := hx.pos j
        unfold r
        field_simp
      exact le_trans (show y i ≤ δ*y j from h.2) ((mul_le_mul_of_nonneg_left
        (cap_side hx h.1 j) hd).trans_eq he)
    rw [ite_eq_right he]
    exact cap_side hx h.1 m
  have hm : volume _ ≤ volume _ := measure_mono hs
  rw [cover_volume hx i hr] at hm
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (div_nonneg hr hx.prod_pos.le)] at hl
  rw [weight,measureReal_def]
  exact (mul_le_mul_of_nonneg_left hl hx.prod_pos.le).trans_eq
    (mul_div_cancel₀ _ hx.prod_pos.ne')

end Hazard
end Prism
end PMix.Fixed
