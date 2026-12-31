module

public import PCoeff.StrandVisit

/-! # A fixed small-product threshold for each prescribed area margin -/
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


variable {δ : ℝ}

theorem product_threshold (C : Channeled π) (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ s t : ℝ, |s| *t < a → bill C s t u < δ * (Speed.length C.L)⁻¹ := by
  let F : ℝ → ℝ := fun y ↦ costFactor k *
    ((1+C.eps⁻¹)*Speed.length C.L*y + toll C*y)
  have hf : Continuous F := by unfold F; fun_prop
  have hr : F 0 < δ * (Speed.length C.L)⁻¹ := by
    simpa [F] using mul_pos hd (fee_pos C.cut)
  have hh := (hf.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ))
  obtain ⟨a,ha,he⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (hh.eventually (gt_mem_nhds hr))).exists
  change 0 < a at ha
  refine ⟨a,ha,?_⟩
  filter_upwards [(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with u hu
  intro s t h
  have h₀ := inv_pos.mp (fee_pos C.cut)
  have h₁ := C.small
  apply lt_of_le_of_lt _ (show F a < _ from he)
  unfold F bill toll costFactor
  gcongr

end Spot
end Peak.Channeled

end PMix.Fixed
