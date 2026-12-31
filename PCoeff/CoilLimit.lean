module

public import PCoeff.CoilClassification
public import PCoeff.OakAmple
public import PCoeff.FlowSeparator

/-! # The two-column estimate needs only the solitary hypothesis -/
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


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}


open RankBand RankBand.Tide Dock PMix.Marker Radial
variable {R : ℝ}

theorem solitary_ample_negligible (C : Channeled π) (hk : 4 ≤ k)
    (hs : Prism.Solitary C.row) (hr : 0 < R) :
    Tendsto (fun u ↦ (pairedLaw C.row C.L C.R).real (Ample C R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨z,hz,_⟩ := separator C.cut C.standard
  exact funded_ample_negligible (z:=z) C (by omega)
    (Prism.Hinge.Coil.funded hk C.standard hs) hr
    (fun i ↦ (fee_pos C.cut).trans_le (source_floor C.cut C.standard hz i))

end Spot
end Peak.Channeled
end PMix.Fixed
