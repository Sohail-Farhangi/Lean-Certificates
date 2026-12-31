module

public import PMix.AccessVisits

/-! # A uniform visit bound on every chart -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

theorem visits (j : ℕ) : (P.rows A j).Visits (2*D.B) := by
  let t := (P.pt j).val.2.2
  let c := (P.pt j).val.2.1
  have F := A.returns (P.edge j)
  have hm : product ℝ (U.path [t]) = U.family.A t := by
    rw [U.path_matrix]
    simp [multiply]
  have h := P.edge j
  have hx : Widths (U.path [t]) (P.pt j).val.1.1 (c • (P.pt (j+1)).val.1.1) :=
    (U.path_walk [t]).width_iff.mpr ⟨fun i ↦ mul_pos F.pos
      ((A.layout (P.pt (j+1))).pos i),by rw [hm]; exact h.1⟩
  have hr : c⁻¹ • (P.pt (j+1)).val.1.2 =
      (P.pt j).val.1.2 ᵥ* product ℝ (U.path [t]) := by
    rw [hm,h.2,inv_smul_smul₀ F.pos.ne']
  refine F.visits (P.rows A j) (P.rows A (j+1)) (U.path_walk [t]) hx hr
    (Admitted.entry U t) (A.bounds (P.pt (j+1))).1.2.2 ?_
  exact (inv_le_comm₀ F.pos (D.stretch t).pos).mpr (A.bounds (P.pt j)).2.1.1

end Path
end PMix.Reversal.Atlas
