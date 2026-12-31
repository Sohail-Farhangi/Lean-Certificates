module

public import PMix.LimitSize

/-! # Compact set of rescaled limiting widths -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}


theorem limit_width (r : Regular D δ U.family.initialHeight ω)
    {w : Row (n+2)} (hw : MapClusterPt w atTop (U.wAt ω)) :
    ∃ s : ℝ, 1 ≤ s ∧ ∃ u : ℕ → Fin U.L.m, w = s • U.tail u 0 := by
  let F := U.family
  let f : ℝ × (ℕ → Fin U.L.m) → Row (n+2) := fun z ↦ z.1 • F.S.code z.2
  have hf : Continuous f :=
    continuous_fst.smul ((F.S.continuous_code F.diam F.hM F.ha).comp continuous_snd)
  have hc : IsCompact (f '' (Icc 1 δ⁻¹ ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image hf
  have h : w ∈ f '' (Icc 1 δ⁻¹ ×ˢ univ) := by
    refine hc.isClosed.mem_of_mapClusterPt hw (Eventually.of_forall fun b ↦ ?_)
    exact ⟨(U.sizeAt ω b,fun j ↦ ω (b+j)),⟨U.size_mem ω r b,mem_univ _⟩,
      (U.width_tail ω b).symm⟩
  obtain ⟨⟨s,u⟩,⟨hs,_⟩,hu⟩ := h
  refine ⟨s,hs.1,u,?_⟩
  rw [← hu,tail]
  simp only [zero_add]
  rfl

end PMix.Reversal.Atlas
