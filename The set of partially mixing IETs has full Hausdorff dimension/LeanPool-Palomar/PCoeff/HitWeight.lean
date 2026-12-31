module

public import PCoeff.AtCut

/-! # Price and measurability of the stopping layer -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


variable [DecidableEq ι] [Fintype ι] {W B E : ℝ} {e : ι → ℝ}

theorem saved (G : Gauge α) (D : ι → Site α) (l : List ι) (n : ℕ)
    (W B : ℝ) (x y : Choices D) :
    (cut D l).put x y ∈ hit G D l n W B ↔ x ∈ hit G D l n W B := by
  change G.roof _ (run D (Independent.retain l.toFinset x y) l) ∈ stopping n W B ↔ _
  rw [prefix_kept]
  rfl

theorem hit_weight (h : Tariff D G p e) (hl : l.Nodup)
    (ha : exp (∑ i, e i) * exp (p*W) ≤ E)
    (x : Choices D) (hx : x ∈ hit G D l n W B) :
    (cut D l).weight x ≤ E * exp (-p*(n:ℝ)/2) := by
  rw [cut_weight]
  refine (h.any x hl).trans ?_
  have he := stop_weight hx (G.apos.trans h.bottom)
  refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (exp_pos _).le

end Charts

end Radial

end PMix.Fixed
