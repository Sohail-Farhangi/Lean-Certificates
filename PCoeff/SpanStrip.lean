module

public import PCoeff.SpanFlip
public import PCoeff.TrailChest
public import PCoeff.HazardImmediate

/-! # Weighted cap bound for a translated narrow strip -/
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

namespace Span
open Hinge.Strand
variable {φ : (Fin k → ℝ) →ₗ[ℝ] ℝ}

def strip (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (i j : Fin k) (δ : ℝ) :=
  {y : Fin k → ℝ | φ (Pi.single i 1) = 1 ∧ |φ y| ≤ δ*y j}

theorem strip_bound (hx : Tall x) (i j : Fin k) (hd : 0 ≤ δ) :
    weight x (strip φ i j δ) ≤ (2:ℝ)^k * δ * (x i / x j) := by
  by_cases h : φ (Pi.single i 1) = 1
  · let r := δ * (x i / x j)
    let Z (m) := (if m = i then r else 1) / x m
    have hr : 0 ≤ r := mul_nonneg hd (div_nonneg (hx.pos i).le (hx.pos j).le)
    have hz (m : Fin k) : 0 ≤ Z m := div_nonneg
      (by split <;> positivity) (hx.pos m).le
    have hs : reflect φ i '' (cap x ∩ strip φ i j δ) ⊆ chest Z := by
      rintro _ ⟨y,hy,rfl⟩
      rw [chest_in]
      intro m
      unfold Z
      rw [read]
      split
      next hm =>
        subst m
        rw [abs_neg]
        have he : δ * (1/x j) = r/x i := by
          have hi := hx.pos i
          have hj := hx.pos j
          unfold r
          field_simp
        exact hy.2.2.trans ((mul_le_mul_of_nonneg_left (cap_side hx hy.1 j) hd).trans_eq he)
      rw [abs_of_pos (hy.1.1 m)]
      exact cap_side hx hy.1 m
    have hm := measure_mono (μ:=volume) hs
    rw [preserve h,chest_vol hz] at hm
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun m _ ↦ mul_nonneg zero_le_two (hz m)),
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hl
    have he : ∏ m, Z m = r / ∏ m, x m := by
      simp [Z,Finset.prod_div_distrib]
    rw [he] at hl
    rw [weight,measureReal_def]
    refine (mul_le_mul_of_nonneg_left hl hx.prod_pos.le).trans_eq ?_
    rw [mul_left_comm,mul_div_cancel₀ _ hx.prod_pos.ne',mul_assoc]
  have he : strip φ i j δ = ∅ := by simp [strip,h]
  rw [he,weight,inter_empty,measureReal_empty,mul_zero]
  exact mul_nonneg (by positivity) (div_nonneg (hx.pos i).le (hx.pos j).le)

end Span
end Hazard
end Prism
end PMix.Fixed
