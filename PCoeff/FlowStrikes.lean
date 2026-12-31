module

public import PCoeff.FlowCost
public import PCoeff.MosaicGroup

/-! # The word bound in terms of the unweighted integer failure count -/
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


open PMix.Fixed.Clock Edge Traverse PMix.Fixed.Mosaic

theorem strikes_bound (C : Channeled π) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H : Block C.row C.L C.R 1} {f : Fin k → ℝ}
      {U : List (Fin k)}, Short H f → height C.row (vector U - f) = 0 →
      (U.length:ℝ) ≤ K * strikes C.row f (spell H) C.label.b := by
  have : NeZero k := C.cut.ne
  obtain ⟨K,hK,h⟩ := short_cost C
  refine ⟨K/C.eps,div_pos hK C.small,?_⟩
  intro H f U hf hu
  obtain ⟨x,hx⟩ := C.cut.right.slice_nonempty
  have he := C.zone.1 x hx
  have hb := (int_miss C.cut C.standard (rail_of C.label.axis) hx he C.small hf).2
  refine (h hx hf hu).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [le_div_iff₀ C.small,mul_assoc,mul_comm (Speed.length _)]
  exact (mul_le_mul_of_nonneg_left (den_lower C.cut H he.1) measureReal_nonneg).trans
    ((mul_comm _ _).le.trans hb)

end Spot
end Peak.Channeled
end PMix.Fixed
