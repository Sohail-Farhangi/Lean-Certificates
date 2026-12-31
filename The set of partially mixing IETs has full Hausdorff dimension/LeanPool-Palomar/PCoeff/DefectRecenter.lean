module

public import PCoeff.DefectAdjust
public import PCoeff.DefectCenter

/-! # Uniform recentering for small disagreement without a compactness argument -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ}

namespace Room

def rate (k : ℕ) (d : ℝ) :=
  (1+d⁻¹) * k + 2*(1+d⁻¹)/d

theorem rate_pos (k : ℕ) (hd : 0 < d) : 0 < rate k d := by unfold rate; positivity

def radius (k : ℕ) (d : ℝ) := min d (d / (18*(rate k d)^3*3))

theorem radius_pos (k : ℕ) (hd : 0 < d) : 0 < radius k d :=
  lt_min hd (div_pos hd (by have := rate_pos k hd; positivity))

def limit (k : ℕ) (d : ℝ) := (radius k d * (radius k d * radius k d)) / (4+radius k d*10)

theorem limit_pos (k : ℕ) (hd : 0 < d) : 0 < limit k d := by
  have := radius_pos k hd
  unfold limit
  positivity

theorem recenter (hc : Calibrated Z hm T) (h : Room m x z d g) (D : Apart m x d)
    (hf : Full p x z P) (hs : Separated p (height p z)) (hh : horizontal W)
    (h₀ : ∑ i, x i = 1) (h₁ : ∑ i, height p z i = 1)
    (hT : T ∈ Icc d 1) (hl : error W s t < limit k d) :
    ∃ u v : ℝ, |u| ≤ d ∧ |v| ≤ d ∧ error W u (t-v) ≤ error W s t ∧
      |u| ≤ rate k d * error W s t ∧ |v| ≤ rate k d * (2*error W s t) := by
  let K := 1+d⁻¹
  have hd := h.pos
  have hK : T ≤ K := hT.2.trans (le_add_of_nonneg_right (by positivity))
  have hK' : 1 ≤ K*T := by
    have ht : 1 ≤ d⁻¹*T := by rw [le_inv_mul_iff₀ hd,mul_one]; exact hT.1
    exact ht.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (hd.le.trans hT.1))
  have he := radius_pos k hd
  have hr := rate_pos k hd
  have h' := (lt_div_iff₀ (by positivity : 0 < 4+radius k d*10)).mp hl
  have hm' : 18*rate k d^3*(3*radius k d) ≤ d := by
    rw [← mul_assoc, mul_comm _ (radius k d)]
    exact (le_div_iff₀ (by positivity : 0 < 18*rate k d^3*3)).mp (min_le_right _ _)
  have hn := center hc h D hf hs hh h₀ h₁ hT hr.le
    ⟨he,min_le_left _ _⟩ hm' (by rwa [mul_comm])
  have hk : 0 ≤ K := by unfold K; positivity
  exact adjust hc h hs hk hK hK'
    (le_add_of_nonneg_right (by unfold K; positivity))
    (le_add_of_nonneg_left (by positivity)) hn s

end Room

end Defect

end PMix.Fixed
