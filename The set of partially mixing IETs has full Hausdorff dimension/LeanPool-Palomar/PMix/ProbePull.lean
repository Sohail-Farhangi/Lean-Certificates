module

public import PMix.ProbeObservations

/-! # Density of pulled horizontal stages in the measure algebra -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


theorem obs_layer (j : ℕ) (V : Set Plane) :
    (P.rows A j).Layer (Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹'
      (P.observation A j ⁻¹' V)) := by
  let C := P.rows A 0
  let R := P.rows A j
  let E := (P.from_start A j).invert C R
  change R.Layer (E ⁻¹' ((C.read ∘ E ∘ R.mark ∘ E.symm) ⁻¹' V))
  have he : E ⁻¹' ((C.read ∘ E ∘ R.mark ∘ E.symm) ⁻¹' V) =
      R.mark ⁻¹' (E ⁻¹' (C.read ⁻¹' V)) := by
    ext a
    simp only [mem_preimage,Function.comp_apply,E.symm_apply_apply]
  rw [he]
  exact R.mark_layer (E ⁻¹' (C.read ⁻¹' V))

end Path
end PMix.Reversal.Atlas
