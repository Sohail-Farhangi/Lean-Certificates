module

public import PCoeff.PressureMaximum

/-! # Theorem B: common dimension and the attained pressure formula -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open Peak Pressure PMix.Lineage
open scoped Classical
variable {n k : ℕ}


/-- Full statement in the arity n+2 used for labelled orders. -/
def TheoremB : Prop :=
  ∀ (n : ℕ) (hk : 4 ≤ n+2),
    (∀ i, Tendsto (lighted hk i).p (𝓝[>] 0) (𝓝 ((n+2:ℕ):ℝ))) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε,
      D (n+2) false u = P (n+2) false u ∧
      P (n+2) false u = Peak.pressureDim (lighted hk) u ∧
      IsGreatest (range (values hk u)) (P (n+2) false u) ∧ pressureZeros hk u

theorem theoremB : TheoremB := by
  intro n hk
  refine ⟨fun i ↦ (lighted hk i).limit,?_⟩
  obtain ⟨ε,hε,he⟩ := formula_lit hk (fun i ↦ Mosaic.reach_shining (bright hk i))
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (unique_small hk)
  refine ⟨min ε δ,lt_min hε hδ,fun u hu ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := he u ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩
  exact ⟨h₁,h₂,h₂.symm ▸ attained hk u,hd ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩⟩

theorem equalityB : EqualityB := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  obtain ⟨ε,hε,he⟩ := (theoremB n hk).2
  exact ⟨ε,hε,fun u hu ↦ (he u hu).1⟩

end PMix.Fixed
