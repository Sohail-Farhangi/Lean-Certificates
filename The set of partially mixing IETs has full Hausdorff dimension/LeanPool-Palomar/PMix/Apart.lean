module

public import PMix.Backward

/-! # Small difference phases have arbitrarily little separated mass -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Real
open scoped Topology
namespace PMix.Cascade

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A} {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℕ} {c C : ℝ}

def apart (ε : ℝ) := {t : ℝ | |t| ∈ Set.Icc ε (1-ε)}

def closePairs (H : ℕ → Row k) (τ : ℝ) (N : ℕ) :=
    {z : ℝ × ℝ | ¬ fault H τ (z.1-z.2) N}

theorem small_apart (r : Regular D δ h ω)
    (g : GridEstimate ν (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C)
    (hc : 0 < c) (hC : 0 ≤ C) {ε b : ℝ} (he : 0 < ε) (hb : 0 < b) :
    ∃ τ > 0, ∀ᶠ N : ℕ in atTop,
      (ν.prod ν).real (closePairs (height A h ω) τ N ∩
        {z | z.1-z.2 ∈ apart ε}) < b := by
  have ha := D.frac
  let q := exp (-(c*(D.a/16)/4))
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  let R := 2 * (C * ν.real Set.univ)
  have ht : Tendsto (fun L : ℕ ↦ q^L/(1-q)*R) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hq).div_const (1-q)).mul_const R
  obtain ⟨L,hl,hl',hL⟩ := ((g.terminal hc hC (by positivity) (pinched r)
    (separated r he p)).and ((ht.eventually (gt_mem_nhds hb)).and
      (eventually_gt_atTop 0))).exists
  have hy := D.rad
  have hB := D.two
  refine ⟨D.η/2/D.B^L, by positivity,?_⟩
  filter_upwards [hl] with N hn
  refine (measureReal_mono (μ:=ν.prod ν) ?_ (measure_ne_top _ _)).trans_lt (hn.trans_lt hl')
  intro z hz
  exact ⟨hz.2,by rw [backward_weight r hz.1]; positivity⟩

end PMix.Cascade
