module

public import PCoeff.FlowLimits

/-! # A common smallness threshold for all gap words -/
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


open PMix.Fixed.Clock Edge

theorem Gently.reduce {u v : ℝ} (h : Gently C u) (h₀ : 0 ≤ v) (h₁ : v ≤ u) : Gently C v := by
  have : NeZero k := C.cut.ne
  have hL := (Speed.length_pos C.L).le
  exact ⟨h₀,h₁.trans_lt h.2.1,h₁.trans_lt h.2.2.1,
    (mul_le_mul_of_nonneg_left h₁ hL).trans_lt h.2.2.2.1,
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hL (by positivity))).trans_lt h.2.2.2.2.1,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ zero_le_two)
      (Room.rate_pos k C.small).le).trans_lt h.2.2.2.2.2⟩

theorem short_cap (C : Channeled π) {H : Block C.row C.L C.R 1}
    (hf : Short H f) {U : List (Fin k)} (hw : height C.row (vector U - f) = 0) :
    (U.length : ℝ) ≤ Speed.length C.L * Speed.length (spell H) := by
  have : NeZero k := C.cut.ne
  obtain ⟨y,hy⟩ := source_exists C.cut C.standard
  have hh := cost_floor (source_floor C.cut C.standard hy) U
  rw [Edge.cost,roof_eq C.standard.1 hw] at hh
  have hi := source_base C.cut C.standard hy
  have he := scale_height (C.cut.loop H) C.standard.1 hi.1 0
  rw [hi.2,mul_one] at he
  exact (inv_mul_le_iff₀ (Speed.length_pos C.L)).mp
    (hh.trans ((hf y hy 0).le.trans he))

theorem threshold (C : Channeled π) :
    ∃ d : ℝ, 0 < d ∧ d < C.eps ∧ Gently C (Speed.length C.L * d) := by
  have : NeZero k := C.cut.ne
  have hL := Speed.length_pos C.L
  obtain ⟨t,ht,h₁,hh⟩ := ((gently C).and (Eventually.and self_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos C.small hL))))).exists
  exact ⟨t/Speed.length C.L,div_pos h₁ hL,(div_lt_iff₀ hL).mpr hh,
    by rwa [mul_div_cancel₀ _ hL.ne']⟩

end Spot
end Peak.Channeled
end PMix.Fixed
