module

public import IET.StripKernelCircle
public import IET.BoundaryFourier

/-!
# A countably supported positive kernel annihilating a frequency band

Scale the clock into the additive circle so every prescribed frequency
has distance at least δ from zero and at most 1/4. A ball of radius δ/3
is disjoint from each such translate. Its normalized correlation is the
Fourier transform of a probability on the integers.
-/

@[expose] public section
noncomputable section

namespace IET.Strip

open IET.StripKernel IET.Boundary MeasureTheory AddCircle

variable {Γ : Type*} [AddCommGroup Γ]

def circularClock (r : Γ →+ ℝ) (b : ℝ) : Γ →+ CircleTime where
  toFun v := (↑(r v / (4*b)) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by rw [map_add, add_div, AddCircle.coe_add]

theorem clock_distance (r : Γ →+ ℝ) {a b : ℝ} (hb : 0 < b) {v : Γ}
    (hmin : a ≤ |r v|) (hmax : |r v| ≤ b) :
    a / (4*b) ≤ ‖circularClock r b v‖ := by
  have hp : 0 < 4*b := by positivity
  change a / (4*b) ≤ ‖(↑(r v / (4*b)) : AddCircle (1 : ℝ))‖
  have hsmall : |r v / (4*b)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_of_pos hp, abs_one, div_le_iff₀ hp]
    linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hsmall, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hmin hp.le

def clockPhase (p : Γ →+ CircleTime) (n : ℤ) : Phase Γ := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  let _ : DiscreteTopology (Multiplicative Γ) := ⟨rfl⟩
  let ψ : Multiplicative Γ →* Circle :=
    { toFun := fun g => AddCircle.toCircle (n • p g.toAdd)
      map_one' := by simp
      map_mul' := by
        intro g h
        change AddCircle.toCircle (n • p (g.toAdd + h.toAdd)) = _
        rw [map_add, smul_add, AddCircle.toCircle_add] }
  exact ⟨ψ, continuous_of_discreteTopology⟩

theorem clockPhase_eval (p : Γ →+ CircleTime) (n : ℤ) (v : Γ) :
    wave v (clockPhase p n) = fourier n (p v) := rfl

theorem ball_separated {δ : ℝ} (hδ : 0 < δ) {x : CircleTime} (hx : δ ≤ ‖x‖) :
    Metric.ball (0 : CircleTime) (δ/3) ∩ (x + ·) ⁻¹' Metric.ball 0 (δ/3) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy, hz⟩
  change x+y ∈ Metric.ball (0 : CircleTime) (δ/3) at hz
  rw [Metric.mem_ball, dist_zero_right] at hy hz
  have he := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at he
  linarith

/-- The desired probability is explicit and does not require r to be injective. -/
theorem cutoffs (r : Γ →+ ℝ) :
    ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ (m : Measure ℤ) (_ : IsProbabilityMeasure m) (ψ : ℤ → Phase Γ),
      ∀ v, a ≤ |r v| → |r v| ≤ b → (∫ n, wave v (ψ n) ∂m) = 0 := by
  intro a b ha hab
  have hb := lt_of_lt_of_le ha hab
  let δ := a / (4*b)
  have hδ : 0 < δ := by unfold δ; positivity
  let s := Metric.ball (0 : CircleTime) (δ/3)
  have hs : MeasurableSet s := measurableSet_ball
  have hpos : 0 < circleMeasure.real s := by
    exact ENNReal.toReal_pos (Metric.measure_ball_pos circleMeasure 0
      (show 0 < δ/3 by positivity)).ne' (measure_ne_top _ _)
  refine ⟨law hs, law_probability hs hpos, clockPhase (circularClock r b), ?_⟩
  intro v hmin hmax
  have hd : s ∩ (circularClock r b v + ·) ⁻¹' s = ∅ :=
    ball_separated hδ (clock_distance r hb hmin hmax)
  simp only [clockPhase_eval, law_fourier, hd, measureReal_empty, Complex.ofReal_zero, zero_div]

end IET.Strip

end
