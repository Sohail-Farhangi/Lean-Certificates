module

public import PCoeff.LineageActual
public import PCoeff.FabricRelation
public import PCoeff.TwistStable

/-! # Persistence of all limiting count relations at the exact integer heights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
open PMix.Fixed PMix.Fixed.Fabric
variable {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}
namespace Admitted
variable (A : U.Admitted ω D δ)


open PMix.Sectors Period
include A in
theorem rel (u : U.states ω) (j : ℕ) (a b : Fin (n+2) → ℤ)
    (he : coord u.val.1.2 a = coord u.val.1.2 b) :
    coord (U.rAt ω j) a = coord (U.rAt ω j) b := by
  apply transfer_coord (A.separated u) he
  intro v w h
  have ht := U.init.absolute.exact_time (U.route_walk ω j) U.init.valid h
  have hs := congrArg (Nat.cast : ℕ → ℝ) ht
  rw [time_eq,time_eq] at hs
  change ((U.scaleAt ω j)⁻¹ • U.roofAt ω j) ⬝ᵥ vector v =
    ((U.scaleAt ω j)⁻¹ • U.roofAt ω j) ⬝ᵥ vector w
  rw [smul_dotProduct,smul_dotProduct,roofAt,U.route_height]
  exact congrArg (fun t : ℝ ↦ (U.scaleAt ω j)⁻¹ • t) hs

end Admitted

end Atlas

end PMix.Lineage
