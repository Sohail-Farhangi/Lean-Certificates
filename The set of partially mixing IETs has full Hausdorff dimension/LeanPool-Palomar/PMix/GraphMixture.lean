module

public import PMix.GraphJoining
public import PMix.Complement

/-! # Exact graph mixture for complementary coefficients

By uniqueness on rectangles, a shared complementary rigidity sequence
has only one possible graph limit. Conversely the mixed graph suffices
for the common-sequence condition.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

def mixture (α : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - α) • μ.map (fun x ↦ (x,x)) + ENNReal.ofReal α • μ.prod μ

variable {T : ℝ → ℝ} {α : ℝ} {ρ : CouplingSpace} {A B : Set ℝ}

theorem mixture_rect (ha : 0 ≤ α) (ha' : α ≤ 1) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    mixture α (A ×ˢ B) = ENNReal.ofReal
      ((1 - α) * μ.real (A ∩ B) + α * μ.real A * μ.real B) := by
  have hd : μ.map (fun x ↦ (x,x)) (A ×ˢ B) = μ (A ∩ B) :=
    Measure.map_apply (measurable_id.prodMk measurable_id) (hA.prod hB)
  have h₁ := sub_nonneg.mpr ha'
  rw [mixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hd, Measure.prod_prod,
    smul_eq_mul, smul_eq_mul, ENNReal.ofReal_add (mul_nonneg h₁ measureReal_nonneg)
      (mul_nonneg (mul_nonneg ha measureReal_nonneg) measureReal_nonneg),
    ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul (mul_nonneg ha measureReal_nonneg),
    ENNReal.ofReal_mul ha, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal, mul_assoc]

theorem PR.graph_mixture (hr : PR T (1 - α)) (hT : MeasurePreserving T μ μ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hp : PM T α) :
    ∃ ρ : CouplingSpace, GraphLimit T ρ ∧ (ρ : Measure (ℝ × ℝ)) = mixture α := by
  obtain ⟨p,hp',hl⟩ := (hp.pr_iff_complementLimit hT.measurable ha).mp hr
  obtain ⟨ρ,ψ,hψ,hρ,hlim⟩ := graph_extract hT hp'
  refine ⟨ρ,hρ,Measure.ext_prod ?_⟩
  intro A B hA hB
  have he := tendsto_nhds_unique
    (graph_tendsto_rect hT (p := p ∘ ψ) (hp'.comp hψ.tendsto_atTop) hlim hA hB)
    ((hl A B hA hB).comp hψ.tendsto_atTop)
  rw [mixture_rect ha ha' hA hB, ← he, rectMass, ofReal_measureReal]

theorem GraphLimit.pr_of_mixture (hρ : GraphLimit T ρ) (hT : MeasurePreserving T μ μ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (he : (ρ : Measure (ℝ × ℝ)) = mixture α) :
    PR T (1 - α) := by
  obtain ⟨p,hp,hl⟩ := hρ
  refine ComplementLimit.pr (q := p) ?_ hp ha
  intro A B hA hB
  have hh := graph_tendsto_rect hT hp hl hA hB
  rwa [rectMass, measureReal_def, he, mixture_rect ha ha' hA hB,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.mpr ha') measureReal_nonneg)
      (mul_nonneg (mul_nonneg ha measureReal_nonneg) measureReal_nonneg))] at hh

end PMix
