module

public import PCoeff.HingeTail

/-! # Retaining a positive fraction of the logarithmic lower bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


open Real

theorem steady (hk : 2 ≤ k) {B σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) (hB : 0 ≤ B)
    {g : ℝ → ℝ} (h : ∀ᶠ u in 𝓝[>] (0:ℝ), D * ((count u : ℝ) * u^(k-1)) ≤
      ((cut k σ u + offset u) * g u + u^k * B) / offset u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), c * scale k u ≤ g u := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e := D / (4 * Real.log 2)
  have he : 0 < e := by unfold e; positivity
  let a := 4 * (k:ℝ) / σ + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨e/2/a,by positivity,?_⟩
  filter_upwards [h,offset_top.eventually (eventually_gt_atTop 0),log_lower k hD,
    tail_loss hk (half_pos he) hB] with u hu ho h₁ h₂
  have hh : e * scale k u * offset u ≤
      (cut k σ u + offset u) * g u + u ^ k * B := (le_div_iff₀ ho).mp (h₁.trans hu)
  rw [div_mul_eq_mul_div,div_le_iff₀ ha]
  apply le_of_mul_le_mul_right _ ho
  unfold cut at hh
  unfold a
  linarith only [hh,h₂]

end Hinge

end Prism
end PMix.Fixed
