module

public import PCoeff.Signal
public import PCoeff.SmallSignal

/-! # The two signs for a component with positive escape coefficient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}

theorem Signal.below (D : Signal S κ) (hk : 4 ≤ k)
    (hχ : S.gauge.Typical χ) (ht : 0 < t) (ht' : 2*t*χ < κ) :
    S.belowOne t := by
  obtain ⟨c,hc,hc'⟩ := excess ht ht'
  have hK := zero_lt_one.trans_le S.gauge.K_ge
  obtain ⟨B,hB,hB'⟩ := small_time (mul_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hK) D.hpos) hc'
  refine S.small_signal hk hB ht c (hχ.1 c hc) _ ((D.law B hB).const_mul D.hi)
    (Eventually.of_forall fun u ↦ D.upper _ _) ?_
  rw [mul_assoc D.hi,← exp_add,show -(κ*B)+2*t*c*B = (2*t*c-κ)*B by ring,
    ← mul_assoc]
  exact hB'

theorem Signal.cross (D : Signal S κ) (hk : 4 ≤ k)
    (hχ : S.gauge.Typical χ) (hx : 0 < χ) (hκ : 0 < κ) :
    (∀ t, 0 < t → t < κ / (2*χ) → S.belowOne t) ∧
    (∀ t, κ / (2*χ) < t → S.aboveOne t) := by
  have hp : 0 < 2*χ := by positivity
  constructor
  · intro t ht hlt
    apply D.below hk hχ ht
    linarith only [(lt_div_iff₀ hp).mp hlt]
  intro t ht
  apply D.above hk hχ ((div_pos hκ hp).trans ht)
  linarith only [(div_lt_iff₀ hp).mp ht]

end Section

end PMix.Fixed
