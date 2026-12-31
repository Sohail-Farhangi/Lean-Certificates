module

public import PMix.SlideArea
public import PMix.SlideFull

/-! # Area is the unique vertically invariant probability -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
namespace Admitted
variable (A : U.Admitted ω D δ)
include A

theorem mass (u : U.states ω) : u.val.1.2 ⬝ᵥ u.val.1.1 = 1 := by
  have hc : Continuous (fun z : U.Cell ↦ z.1.2 ⬝ᵥ z.1.1) := by
    simp only [dotProduct]
    fun_prop
  apply (isClosed_eq hc (continuous_const (y := 1))).mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
  refine Eventually.of_forall fun b ↦ ?_
  change ((U.scaleAt ω b)⁻¹ • U.roofAt ω b) ⬝ᵥ
    (U.scaleAt ω b • (U.stage ω b).width) = 1
  have he : U.roofAt ω b ⬝ᵥ (U.stage ω b).width = 1 :=
    (U.stage ω b).area (U.family.normalized ω)
  rw [smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul,mul_one,
    inv_mul_cancel₀ (show 0 < U.scaleAt ω b from (A.reg.at_height b).pos).ne']

theorem probability (u : U.states ω) : IsProbabilityMeasure (A.layout u).rows.area :=
  (A.layout u).rows.prob (A.mass u)

end Admitted

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)

theorem eq_area {ν : Measure (P.rows A 0).Points} [IsProbabilityMeasure ν]
    (hv : (P.rows A 0).Invariant ν) : ν = (P.rows A 0).area := by
  have := A.probability (P.pt 0)
  exact P.vertical_unique A hv (P.rows A 0).v_area

end Path
end PMix.Reversal.Atlas
