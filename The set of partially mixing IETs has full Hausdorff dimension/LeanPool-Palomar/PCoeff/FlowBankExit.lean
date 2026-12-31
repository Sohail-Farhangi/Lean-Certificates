module

public import PCoeff.FlowReturn
public import PCoeff.TraverseScale
public import PCoeff.SplitEscape

/-! # A matching lower bound on the horizontal scale -/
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


open Radial Radial.Upper
theorem exit_bound (hx : x ∈ slice C.R) (hz : z ∈ source C.row C.L)
    (hu : Gently C u) (h : Wins H u x z f) (hs : s = C.row.jump (widthMap H x) ⬝ᵥ f) :
    0 < |s| ∧ ∀ i, ((den H x)⁻¹ • x) i ≤ C.eps⁻¹ * |s| := by
  obtain ⟨i,hi⟩ := beyond C.cut C.standard hx hz hu.2.1 h
  rw [← hs] at hi
  have h₀ := C.small
  have h₁ := ((C.zone.1 x hx).1 i).trans_lt hi
  have hd : 0 < den H x := mass_pos (C.cut.loop H).positiveColumns.col hx.2
  have hn := slice_normal C.cut hx
  refine ⟨pos_of_mul_pos_right (h₀.trans h₁) hd.le,?_⟩
  intro j
  have hj : x j ≤ 1 :=
    (Finset.single_le_sum (f:=x) (fun a _ ↦ (hn.1 a).le) (Finset.mem_univ j)).trans_eq hn.2
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,inv_mul_eq_div,div_le_div_iff₀ hd h₀]
  exact (mul_le_of_le_one_left h₀.le hj).trans (h₁.le.trans_eq (mul_comm ..))

end Spot
end Peak.Channeled
end PMix.Fixed
