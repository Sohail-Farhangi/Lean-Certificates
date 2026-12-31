module

public import PCoeff.StrandApart
public import PCoeff.StrandRange

/-! # A finite-volume majorant with only the large-product remainder -/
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


open Dock Radial
variable {δ : ℝ}

theorem local_upper (hc : Prism.Solitary C.row) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      normalizer C.row C.L C.R * pairedLaw C.row C.L C.R (observed (test C.row C.L C.R) u) ≤
        upperCost C.row u δ + normalizer C.row C.L C.R * pairedLaw C.row C.L C.R (burst C u a) := by
  obtain ⟨a,ha,hh⟩ := product_threshold C hd.1
  refine ⟨a,ha,?_⟩
  filter_upwards [hh,gently C] with u hu hg
  have he := (measure_mono (μ:=pairedLaw C.row C.L C.R) (apart hc hg hd hu)).trans
    (measure_union_le _ _)
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ normalizer C.row C.L C.R from bot_le)).trans ?_
  rw [mul_add]
  exact add_le_add (cover_bound C.cut C.standard C.clean) le_rfl

end Spot
end Peak.Channeled

end PMix.Fixed
