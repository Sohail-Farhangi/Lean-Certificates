module

public import PMix.Boxes
public import PMix.GraphJoining

/-! # Lower bounds for product correlations on boxes

Fix any single graph limit. Along its witnessing sequence both one-dimensional
correlations in a product converge. Their lower bounds multiply, and the
resulting inequalities add over the disjoint pieces on either side.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix

theorem iterate_prod_map (T : ℝ → ℝ) (n : ℕ) (x : ℝ × ℝ) :
    (Prod.map T T)^[n] x = (T^[n] x.1, T^[n] x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Prod.map_apply]

namespace Boxes

def ProductBound (T : ℝ → ℝ) (α : ℝ) (p : ℕ → ℕ) (U V : Set (ℝ × ℝ)) : Prop :=
  ∃ x : ℝ, Tendsto (fun j ↦ (μ.prod μ).real (U ∩ (Prod.map T T)^[p j] ⁻¹' V))
    atTop (𝓝 x) ∧ α^2 * (μ.prod μ).real U * (μ.prod μ).real V ≤ x

variable {T : ℝ → ℝ} {α : ℝ} {p : ℕ → ℕ} {ρ : CouplingSpace}
  {U V W : Set (ℝ × ℝ)}

theorem ProductBound.add_left (hT : Measurable T) (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hd : Disjoint U V)
    (h₁ : ProductBound T α p U W) (h₂ : ProductBound T α p V W) :
    ProductBound T α p (U ∪ V) W := by
  obtain ⟨x,hx,hax⟩ := h₁
  obtain ⟨y,hy,hay⟩ := h₂
  refine ⟨x + y, ?_, ?_⟩
  · apply (hx.add hy).congr'
    refine .of_forall fun j ↦ ?_
    simp only [union_inter_distrib_right]
    exact (measureReal_union (hd.mono inter_subset_left inter_subset_left)
      (hV.inter (hW.preimage ((hT.prodMap hT).iterate (p j))))).symm
  · rw [measureReal_union hd hV, mul_add, add_mul]
    exact add_le_add hax hay

theorem ProductBound.add_right (hT : Measurable T) (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hd : Disjoint U V)
    (h₁ : ProductBound T α p W U) (h₂ : ProductBound T α p W V) :
    ProductBound T α p W (U ∪ V) := by
  obtain ⟨x,hx,hax⟩ := h₁
  obtain ⟨y,hy,hay⟩ := h₂
  refine ⟨x + y, ?_, ?_⟩
  · apply (hx.add hy).congr'
    refine .of_forall fun j ↦ ?_
    simp only [preimage_union, inter_union_distrib_left]
    exact (measureReal_union ((hd.preimage _).mono inter_subset_right inter_subset_right)
      (hW.inter (hV.preimage ((hT.prodMap hT).iterate (p j))))).symm
  · rw [measureReal_union hd hV, mul_add]
    exact add_le_add hax hay

theorem product_bound (hT : MeasurePreserving T μ μ) (hpm : PM T α) (ha : 0 ≤ α)
    (hp : Tendsto p atTop atTop) (hl : Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ))
    (hu : Boxes U) (hv : Boxes V) : ProductBound T α p U V := by
  have hρ : GraphLimit T ρ := ⟨p,hp,hl⟩
  have hr := (pm_iff_graph_rect hT).mp hpm ρ hρ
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
          _ ≤ _ := mul_le_mul (hr A C hA hC) (hr B D hB hD)
            (mul_nonneg (mul_nonneg ha measureReal_nonneg) measureReal_nonneg) measureReal_nonneg

end Boxes
end PMix
