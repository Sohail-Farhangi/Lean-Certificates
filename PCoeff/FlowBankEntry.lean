module

public import PCoeff.FlowStretch

/-! # Stationary near-hits satisfy the area comparison hypotheses -/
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


theorem entry_frame (X : Spot C) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u))
    (hs : s = C.row.jump X.w ⬝ᵥ f) (ht : t = height C.row X.z ⬝ᵥ f) :
    Frame (breadth C s t u) (stretch C t) C.row X.w X.z f s := by
  have h₀ := fee_pos C.cut
  have h₁ := source_base C.cut C.standard X.rear
  have hx := slice_normal C.cut X.front
  subst t
  have hT := zero_lt_one.trans_le (X.time_pos hu h).2.1
  have h₂ := C.small
  have ha : 0 ≤ C.eps⁻¹ * |s| := by positivity
  have hm := missed_upper C.cut C.standard C.bent C.swept X.front X.rear hu.1 h
  rw [missed_eq C.standard.1 hx.1 hs] at hm
  refine ⟨C.standard.1,hx,fun i ↦ h₀.trans_le (source_floor C.cut C.standard X.rear i),
    fun i ↦ (height_le h₁.1 i).trans_eq h₁.2,(X.time_pos hu h).2.2,?_,?_⟩
  · have hb := measureReal_nonneg.trans hm
    exact (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right (div_nonneg hb hT.le))
  refine hm.trans ?_
  rw [breadth,show ∀ a b : ℝ, |s| + a + b - |s| = a+b by intros; ring,
    add_mul,div_mul_cancel₀ _ hT.ne']
  exact le_add_of_nonneg_left (mul_nonneg ha hT.le)

end Spot
end Peak.Channeled
end PMix.Fixed
