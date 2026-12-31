module

public import PCoeff.DefectTest
public import PCoeff.DefectRecenter

/-! # Combining recentering and the right-endpoint estimate -/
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

open scoped Matrix
namespace Room
variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)} {r : ℝ}


def tick (d : ℝ) := d^3 / 4

def fine (k : ℕ) (d : ℝ) :=
  min 1 (min (limit k d) (tick d / (2*rate k d)))

theorem tick_pos (hd : 0 < d) : 0 < tick d := by unfold tick; positivity

theorem fine_pos (k : ℕ) (hd : 0 < d) : 0 < fine k d :=
  lt_min zero_lt_one (lt_min (limit_pos k hd)
    (div_pos (tick_pos hd) (mul_pos (by norm_num) (rate_pos k hd))))

theorem duration (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (h : Room m x z d g) (D : Apart m x d)
    (hf : Full p x z P) (hs : Separated p (height p z)) (hh : horizontal W)
    (h₀ : ∑ i, x i = 1) (h₁ : ∑ i, height p z i = 1)
    (hT : height p z ⬝ᵥ x ∈ Icc d 1) (hμ : μ.real Set.univ = 1)
    (hr : 1 ≤ r) (ht : tick d ≤ t) (ht' : t ≤ tick d * r)
    (he : error W s t ≤ e) (hl : e < fine k d) :
    ∃ w : List (Fin k), cost (height p z) w < d^3 * r ∧
      Return.Above p x z (vector w) (1-e) := by
  obtain ⟨he₁,he₂,he₃⟩ := show e < 1 ∧ e < limit k d ∧ e < tick d / (2*rate k d) by
    simpa only [fine,lt_min_iff] using hl
  obtain ⟨u,v,hu,_,h',_,hv⟩ := recenter hc h D hf hs hh h₀ h₁ hT (he.trans_lt he₂)
  have hp := rate_pos k h.pos
  have hv' : |v| < tick d := by
    have hq := (lt_div_iff₀ (mul_pos (by norm_num) hp)).mp (he.trans_lt he₃)
    linarith only [hv,hq]
  have hq : 0 < t-v := sub_pos.mpr ((le_abs_self v).trans_lt (hv'.trans_le ht))
  obtain ⟨w,hw,hw₁,hw₂⟩ := h.test hc hf hs hμ hu hq (h'.trans_lt (he.trans_lt he₁))
  refine ⟨w,?_,hw₁,?_⟩
  · have hq' := le_mul_of_one_le_right (tick_pos h.pos).le hr
    have hq'' := (neg_le_abs v).trans_lt hv'
    unfold tick at ht' hq' hq''
    linarith only [ht',hq',hq'',hw,pow_pos h.pos 3]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (h'.trans he) 1)
    (h.pos.le.trans hT.1)).trans hw₂

end Room

end Defect

end PMix.Fixed
