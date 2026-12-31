module

public import PCoeff.FlowReturn
public import PCoeff.BankWeighted

/-! # Enlarging the vertical scale by a chart constant -/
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


def stretch (C : Channeled π) (t : ℝ) := Speed.length C.L * t

def toll (C : Channeled π) := Speed.length C.L * (1+Speed.length C.L)

def breadth (C : Channeled π) (s t u : ℝ) :=
  |s| + C.eps⁻¹ * |s| + toll C * u / stretch C t

theorem time_pos (X : Spot C) (hu : Gently C u)
    (h : Above C.row X.w X.z f (1-u)) :
    0 < height C.row X.z ⬝ᵥ f ∧ 1 ≤ stretch C (height C.row X.z ⬝ᵥ f) ∧
    height C.row X.z ⬝ᵥ f ≤ stretch C (height C.row X.z ⬝ᵥ f) := by
  have h₀ := fee_pos C.cut
  have h₁ := (source_floor C.cut C.standard X.rear C.label.a).trans
    ((le_add_of_nonneg_right C.small.le).trans (X.barrier hu h))
  have h₂ := h₀.trans_le h₁
  have h₃ := C.cut.large.trans_le (Speed.length_ge C.L)
  refine ⟨h₂,?_,le_mul_of_one_le_left h₂.le h₃.le⟩
  rw [stretch,mul_comm]
  exact (inv_le_iff_one_le_mul₀ (inv_pos.mp h₀)).mp h₁

end Spot
end Peak.Channeled
end PMix.Fixed
