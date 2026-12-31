module

public import PCoeff.FlowBankEntry
public import PCoeff.FlowBankExit

/-! # The chart price of a comparison -/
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

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


def bill (C : Channeled π) (s t u : ℝ) :=
  costFactor k * ((1 + C.eps⁻¹) * Speed.length C.L * (|s| * t) + toll C * u)

theorem paid (hT : 1 ≤ stretch C t) :
    bill C s t u = costFactor k * breadth C s t u * stretch C t := by
  rw [bill,breadth,mul_assoc (costFactor k),add_mul _ _ (stretch C t),
    div_mul_cancel₀ _ (zero_lt_one.trans_le hT).ne']
  unfold stretch
  ring

theorem can_pay (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f)
    (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f)
    (ht : t = height C.row z ⬝ᵥ f) :
    0 < breadth C s t u ∧ ∀ i, ((den H x)⁻¹ • x) i ≤ breadth C s t u := by
  let A : Spot C := ⟨widthMap H x,z,(width_apply C.cut H hx).1,hz⟩
  obtain ⟨h₁,h₂⟩ := exit_bound hx hz hu h hs
  have hT : 1 ≤ stretch C t := ht.symm ▸ (A.time_pos hu h.2).2.1
  have h₀ := inv_pos.mp (fee_pos C.cut)
  have he := C.small
  have h₃ := hu.1
  have h₄ := zero_lt_one.trans_le hT
  unfold breadth toll
  refine ⟨by positivity,fun i ↦ (h₂ i).trans ?_⟩
  exact (le_add_of_nonneg_left h₁.le).trans (le_add_of_nonneg_right (by positivity))

end Spot
end Peak.Channeled
end PMix.Fixed
