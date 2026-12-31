module

public import PMix.PictureStep
public import PMix.PickScale

/-! # Choosing central stages on the scale of a graph sequence -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

include A in
theorem matching (hk : Tendsto k atTop atTop) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto b atTop atTop ∧
    ∀ j, (U.scaleAt ω (b j))⁻¹ * (k (a j) : ℝ) ∈ Icc 2 (2*D.B) := by
  have ht : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hu (j : ℕ) : ∃ a ≥ j, 2 * U.scaleAt ω j ≤ (k a : ℝ) :=
    ((eventually_ge_atTop j).and (ht.eventually (eventually_ge_atTop _))).exists
  choose a ha h using hu
  choose b hb h₁ h₂ using fun j ↦ pick_scale A.reg j (h j)
  refine ⟨a,b,tendsto_atTop_mono ha tendsto_id,tendsto_atTop_mono hb tendsto_id,fun j ↦ ?_⟩
  rw [mem_Icc,le_inv_mul_iff₀ (A.scale_pos _),inv_mul_le_iff₀ (A.scale_pos _),
    mul_comm (U.scaleAt ω (b j)) 2,mul_comm (U.scaleAt ω (b j)) (2*D.B)]
  exact ⟨h₁ j,h₂ j⟩

end Admitted
end PMix.Reversal.Atlas
