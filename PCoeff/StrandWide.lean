module

public import PCoeff.FlowDominant
public import PCoeff.StrandReduce

/-! # The selected column is wide compared with the full jump -/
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


open Prism.Hinge Prism.Hinge.Strand


theorem twice (C : Channeled π) (hu : Gently C u) (ht : 0 < stretch C t) (s : ℝ) :
    2*|s| ≤ breadth C s t u := by
  have hk : 1 ≤ (k:ℝ) := by
    have hi := C.cut.ne
    exact_mod_cast (show 1 ≤ k from Nat.pos_of_ne_zero hi.out)
  have h₀ := hk.trans (Speed.length_ge C.L)
  have he := C.short.trans_le (inv_le_one_of_one_le₀ h₀)
  have hs := one_le_inv₀ C.small |>.mpr he.le
  have hh := mul_le_mul_of_nonneg_right hs (abs_nonneg s)
  have hv := hu.1
  unfold breadth toll
  exact le_trans (by linarith only [hh] : 2*|s| ≤ |s| + C.eps⁻¹ * |s|)
    (le_add_of_nonneg_right (by positivity))

end Spot
end Peak.Channeled

end PMix.Fixed
