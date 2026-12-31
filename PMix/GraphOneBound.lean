module

public import PMix.GraphSingular

/-! # A product estimate from a single graph limit -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix
namespace Boxes

variable {T : ℝ → ℝ} {α : ℝ} {p : ℕ → ℕ} {ρ : CouplingSpace}
  {U V W : Set (ℝ × ℝ)}

theorem one_bound (hT : MeasurePreserving T μ μ) (hpm : ENNReal.ofReal α • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))) (ha : 0 ≤ α)
    (hp : Tendsto p atTop atTop) (hl : Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ))
    (hu : Boxes U) (hv : Boxes V) : ProductBound T α p U V := by
  have hr := product_lower_rect ha hpm
  induction hu with
  | join _ h hd ih₁ ih₂ => exact ih₁.add_left hT.measurable h.measurable hv.measurable hd ih₂
  | @rect A B hA hB =>
    induction hv with
    | join _ h hd ih₁ ih₂ =>
      exact ih₁.add_right hT.measurable h.measurable (hA.prod hB) hd ih₂
    | @rect C D hC hD =>
      refine ⟨rectMass ρ A C * rectMass ρ B D, ?_, ?_⟩
      · apply ((graph_tendsto_rect hT hp hl hA hC).mul (graph_tendsto_rect hT hp hl hB hD)).congr'
        refine .of_forall fun j ↦ ?_
        have he : (A ×ˢ B) ∩ (Prod.map T T)^[p j] ⁻¹' (C ×ˢ D) =
            ((A ∩ T^[p j] ⁻¹' C) ×ˢ (B ∩ T^[p j] ⁻¹' D)) := by
          ext x
          simp only [mem_inter_iff, mem_prod, mem_preimage, iterate_prod_map]
          tauto
        simp only [he, measureReal_prod_prod, corr]
      · rw [measureReal_prod_prod, measureReal_prod_prod]
        calc
          _ = (α * μ.real A * μ.real C) * (α * μ.real B * μ.real D) := by ring
          _ ≤ _ := mul_le_mul (hr A C) (hr B D)
            (mul_nonneg (mul_nonneg ha measureReal_nonneg) measureReal_nonneg) measureReal_nonneg

end Boxes
end PMix
