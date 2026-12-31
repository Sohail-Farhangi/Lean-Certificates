module

public import PCoeff.FlowThreshold

/-! # Elapsed words cost a proportional number of missed levels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse

theorem short_cost (C : Channeled π) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H : Block C.row C.L C.R 1} {f x : Fin k → ℝ}
      {U : List (Fin k)}, x ∈ slice C.R → Short H f →
      height C.row (vector U - f) = 0 →
      (U.length:ℝ) ≤ K * (Traverse.missed C.row (widthMap H x) f * Speed.length (spell H)) := by
  have : NeZero k := C.cut.ne
  obtain ⟨d,hd,hd',hg⟩ := threshold C
  let L := Speed.length C.L
  let K := L * (Room.rate k C.eps * (2*L))
  have hL : 0 < L := Speed.length_pos _
  refine ⟨max K (L/d),lt_max_of_lt_right (div_pos hL hd),?_⟩
  intro H f x U hx hf he
  let b := Traverse.missed C.row (widthMap H x) f
  have hb : 0 ≤ b := measureReal_nonneg
  have hP := (Speed.length_pos (spell H)).le
  rcases le_total b d with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hb hP))
    have hi := hg.reduce (mul_nonneg hL.le hb) (mul_le_mul_of_nonneg_left h hL.le)
    refine (by_miss C hb (h.trans_lt hd') hi hx hf le_rfl he).trans_eq ?_
    unfold K L
    ring
  refine (short_cap C hf he).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hb hP))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_mul_cancel₀ L hd.ne').ge.trans (mul_le_mul_of_nonneg_left h (div_pos hL hd).le)) hP

end Spot
end Peak.Channeled
end PMix.Fixed
