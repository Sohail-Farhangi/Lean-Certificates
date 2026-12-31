module

public import PCoeff.FlintPair
public import PCoeff.FlintPivot
public import PCoeff.FlowDominant

/-! # The width threshold at the entrance is uniform in the return block -/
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


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open RankBand.Harbor Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


def Readied (C : Channeled π) (a u : ℝ) :=
  toll C*u + (Speed.length C.L*u)/a < (Speed.length C.L)⁻¹ * C.eps

theorem readied (C : Channeled π) (a : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Readied C a u := by
  let F : ℝ → ℝ := fun u ↦ toll C*u + (Speed.length C.L*u)/a
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 0 < (Speed.length C.L)⁻¹ * C.eps := by
    simpa only [F,mul_zero,zero_div,add_zero] using mul_pos (fee_pos C.cut) C.small
  exact (hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.eventually (gt_mem_nhds he)

end Spot
end Peak.Channeled
end PMix.Fixed
