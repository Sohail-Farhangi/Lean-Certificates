module

public import PCoeff.HazardCover
public import PCoeff.Undo
public import PMix.RawRadial
public import PMix.Gaps

/-! # A homogeneous measurable alarm for a future imbalanced subtraction -/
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


open Suspend

def alarm (p : Rows (Fin k)) (D δ : ℝ) :=
  {y : Fin k → ℝ | ∃ l e, (∃ q, Walk p (l++[e]) q) ∧ Speed.length (l++[e]) ≤ D ∧
    y ∈ raw (l++[e]) ∧ undo (l++[e]) y ∈ narrow e.winner e.loser δ}

theorem alarm_meas (p : Rows (Fin k)) (D δ : ℝ) : MeasurableSet (alarm p D δ) := by
  unfold alarm
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun e ↦ ?_
  by_cases h : (∃ q, Walk p (l++[e]) q) ∧ Speed.length (l++[e]) ≤ D
  · obtain ⟨⟨q,hw⟩,hd⟩ := h
    have hh : ∃ q, Walk p (l++[e]) q := ⟨q,hw⟩
    simp only [hh,hd,true_and,ofPred_and]
    exact hw.raw_open.measurableSet.inter ((measurableSet_le (measurable_pi_apply e.winner)
      (measurable_const.mul (measurable_pi_apply e.loser))).preimage
        (undo (l++[e])).continuous_of_finiteDimensional.measurable)
  simp only [← and_assoc,h,false_and]
  simp

theorem alarm_smul (h : y ∈ alarm p D δ) (ha : 0 < a) : a • y ∈ alarm p D δ := by
  obtain ⟨l,e,hg,hd,hy,hz⟩ := h
  refine ⟨l,e,hg,hd,raw_smul hy ha,?_⟩
  unfold narrow at hz ⊢
  simp only [mem_ofPred_eq,map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm δ a,
    mul_le_mul_iff_right₀ ha]
  exact hz

theorem alarm_iff (ha : 0 < a) : a • y ∈ alarm p D δ ↔ y ∈ alarm p D δ :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ ha.ne'] using alarm_smul h (inv_pos.mpr ha),
    fun h ↦ alarm_smul h ha⟩

end Hazard
end Prism
end PMix.Fixed
