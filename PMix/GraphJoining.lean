module

public import PMix.GraphRect
public import PMix.Cluster
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Graph limits are self-joinings; testing partial mixing

To obtain invariance, we do not presume that an exchange is continuous.
Use measurable rectangles and the exact invariance of each approximant.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

variable {T : ℝ → ℝ} {ρ : CouplingSpace} {α : ℝ} {A B : Set ℝ}

theorem corr_invariant (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    corr T (T ⁻¹' A) (T ⁻¹' B) n = corr T A B n := by
  have he : T ⁻¹' A ∩ T^[n] ⁻¹' (T ⁻¹' B) = T ⁻¹' (A ∩ T^[n] ⁻¹' B) := by
    ext x
    change (T x ∈ A ∧ T (T^[n] x) ∈ B) ↔ (T x ∈ A ∧ T^[n] (T x) ∈ B)
    rw [← Function.iterate_succ_apply' T n x, Function.iterate_succ_apply]
  unfold corr
  rw [he]
  exact hT.measureReal_preimage (hA.inter (hB.preimage (hT.iterate n).measurable)).nullMeasurableSet

theorem GraphLimit.preserves (h : GraphLimit T ρ) (hT : MeasurePreserving T μ μ) :
    MeasurePreserving (Prod.map T T) (ρ : Measure (ℝ × ℝ)) (ρ : Measure (ℝ × ℝ)) := by
  obtain ⟨p,hp,hl⟩ := h
  have hm := hT.measurable.prodMap hT.measurable
  refine ⟨hm, Measure.ext_prod ?_⟩
  intro A B hA hB
  rw [Measure.map_apply hm (hA.prod hB)]
  have hh := graph_tendsto_rect hT hp hl (hA.preimage hT.measurable) (hB.preimage hT.measurable)
  simp only [corr_invariant hT hA hB] at hh
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique hh (graph_tendsto_rect hT hp hl hA hB))

theorem corr_cluster_iff_graph (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) {x : ℝ} :
    MapClusterPt x atTop (corr T A B) ↔
      ∃ ρ : CouplingSpace, GraphLimit T ρ ∧ rectMass ρ A B = x := by
  constructor
  · intro hx
    obtain ⟨p,hp,hx'⟩ := hx.tendsto_subseq
    obtain ⟨ρ,ψ,hψ,hρ,hl⟩ := graph_extract hT hp.tendsto_atTop
    exact ⟨ρ,hρ,tendsto_nhds_unique
      (graph_tendsto_rect hT (p := p ∘ ψ) (hp.tendsto_atTop.comp hψ.tendsto_atTop)
        hl hA hB) (hx'.comp hψ.tendsto_atTop)⟩
  · rintro ⟨ρ,⟨p,hp,hl⟩,rfl⟩
    have hm := (graph_tendsto_rect hT hp hl hA hB).mapClusterPt
    exact (show MapClusterPt _ (map p atTop) (corr T A B) from by
      rw [mapClusterPt_def, map_map]
      exact hm).mono hp

theorem pm_iff_graph_rect (hT : MeasurePreserving T μ μ) :
    PM T α ↔ ∀ ρ : CouplingSpace, GraphLimit T ρ →
      ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
        α * μ.real A * μ.real B ≤ rectMass ρ A B := by
  rw [pm_iff_cluster]
  constructor
  · intro h ρ hρ A B hA hB
    exact h A B hA hB _ ((corr_cluster_iff_graph hT hA hB).mpr ⟨ρ,hρ,rfl⟩)
  intro h A B hA hB x hx
  obtain ⟨ρ,hρ,rfl⟩ := (corr_cluster_iff_graph hT hA hB).mp hx
  exact h ρ hρ A B hA hB

theorem product_lower_rect (ha : 0 ≤ α)
    (h : ENNReal.ofReal α • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))) (A B : Set ℝ) :
    α * μ.real A * μ.real B ≤ rectMass ρ A B := by
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (h (A ×ˢ B))
  rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← mul_assoc] at hle
  exact hle

theorem PM.of_graph_domination (hT : MeasurePreserving T μ μ) (ha : 0 ≤ α)
    (h : ∀ ρ : CouplingSpace, GraphLimit T ρ →
      ENNReal.ofReal α • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))) : PM T α :=
  (pm_iff_graph_rect hT).mpr fun ρ hρ A B _ _ ↦ product_lower_rect ha (h ρ hρ) A B

end PMix
