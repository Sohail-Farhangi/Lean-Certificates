module

public import PMix.GraphJoining
public import PMix.GraphDiagonal
public import PMix.Scheme

/-! # The graph-measure form of the comparison estimate

The estimates for the graph giving the correlation and the graph
realizing an aligned count need not be witnessed by the same times.
We do not assume the diagonal mass varies continuously in the graph.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix
variable {T : ℝ → ℝ} {ρ : CouplingSpace} {r s : ℝ}

theorem AttainsNear.mono (h : AttainsNear T r) (hs : s ≤ r) : AttainsNear T s :=
  fun b hb ↦ h b (hb.trans_le hs)

theorem attainsNear_iff_graph (hT : MeasurePreserving T μ μ) :
    AttainsNear T r ↔ ∃ ρ : CouplingSpace, GraphLimit T ρ ∧ r ≤ diagonalMass ρ := by
  refine ⟨fun h ↦ h.exists_graph hT, ?_⟩
  rintro ⟨ρ,hρ,hr⟩
  exact (hρ.attainsNear hT.measurable).mono hr

theorem GraphLimit.diagonal_le (h : GraphLimit T ρ) (hT : MeasurePreserving T μ μ)
    (hpm : PM T s) : diagonalMass ρ ≤ 1 - s :=
  (h.attainsNear hT.measurable).bound hT hpm

theorem AlignmentData.of_graph (hT : MeasurePreserving T μ μ)
    (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (h : ∃ z : ℝ, z < 1 ∧ ∀ ρ : CouplingSpace, GraphLimit T ρ →
      ∃ r : ℝ, r ≤ z ∧ AttainsNear T r ∧
        ENNReal.ofReal (1 - r) • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))) : AlignmentData T := by
  obtain ⟨z,hz,hl⟩ := h
  refine ⟨hpos,z,hz,?_⟩
  intro A B hA hB x hx
  obtain ⟨ρ,hρ,rfl⟩ := (corr_cluster_iff_graph hT hA hB).mp hx
  obtain ⟨r,hr,ha,he⟩ := hl ρ hρ
  exact ⟨r,hr,ha,product_lower_rect (sub_nonneg.mpr (hr.trans hz.le)) he A B⟩

theorem AlignmentData.of_graph_pair (hT : MeasurePreserving T μ μ)
    (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (hs : 0 < s)
    (hfirst : ∀ ρ : CouplingSpace, GraphLimit T ρ →
      ENNReal.ofReal s • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ)))
    (hpair : ∀ ρ : CouplingSpace, GraphLimit T ρ →
      ∃ ρ' : CouplingSpace, GraphLimit T ρ' ∧
        ENNReal.ofReal (1 - diagonalMass ρ') • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))) :
    AlignmentData T := by
  have hp := PM.of_graph_domination hT hs.le hfirst
  refine AlignmentData.of_graph hT hpos ⟨1 - s, sub_lt_self _ hs, ?_⟩
  intro ρ hρ
  obtain ⟨ρ',hρ',hle⟩ := hpair ρ hρ
  exact ⟨diagonalMass ρ', hρ'.diagonal_le hT hp, hρ'.attainsNear hT.measurable, hle⟩

end PMix
