module

public import PMix.ChartDominated
public import PMix.ChartFinite

/-! # One compact envelope for all the finite-stage planar domains -/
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



def boxPlane (δ : ℝ) : Set Plane := Icc 0 δ⁻¹ ×ˢ Icc 0 1

theorem compact_plane : IsCompact (boxPlane δ) := isCompact_Icc.prod isCompact_Icc

include A in
theorem bounded_domain (j : ℕ) : domain (U.wAt ω j) (U.rAt ω j) ⊆ boxPlane δ := by
  rintro p ⟨i,hi,hy⟩
  have hw : ∀ k, 0 < U.wAt ω j k := fun k ↦
    mul_pos (A.scale_pos j) ((U.stage ω j).positive k)
  have h := reversal_valid (n+1)
  have hx := piece_subset_base h.1 (fun k ↦ (h.2.2 k).1) hw i hi
  have he : total (U.wAt ω j) ≤ δ⁻¹ := by
    rw [wAt,total_smul]
    exact (U.size_mem ω A.reg j).2
  exact ⟨⟨hx.1,hx.2.le.trans he⟩,hy.1,hy.2.le.trans ((U.in_box ω A.reg j).1.2.2 i)⟩

include A in
theorem error_meas (t : ℝ) (i : Fin (n+2)) (j : ℕ) : MeasurableSet (errorAt U ω δ t i j) :=
  (dispute_meas (A.translate_meas t j) (slice_meas _ _ _)).inter (domain_meas _ _)

end Admitted
end PMix.Reversal.Atlas
