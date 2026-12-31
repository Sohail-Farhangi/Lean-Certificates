module

public import PMix.BundleBase

/-! # Recovering the coded strip from its abscissa -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

abbrev wcode (u : Ω) : Strip (M.w u) → Fin (n+1) × ℝ := Subtype.val

omit [NeZero n] in
theorem split_at {c : Ω → Fin (n+1) → ℝ} (hc : ∀ i, Measurable (fun u ↦ c u i))
    {x : Ω → ℝ} (hx : Measurable x)
    (hu : ∀ u, ∃! i, x u ∈ Ico (c u i) (c u i + M.w u i))
    (p : ∀ u, Strip (M.w u))
    (he : ∀ u, x u = c u (p u).val.1 + (p u).val.2) : Coded M.wcode p := by
  have hs (u) : x u ∈ Ico (c u (p u).val.1) (c u (p u).val.1+M.w u (p u).val.1) := by
    rw [he]
    exact ⟨le_add_of_nonneg_right (p u).property.1,add_lt_add_right (p u).property.2 _⟩
  have hi : Measurable fun u ↦ (p u).val.1 := by
    refine measurable_to_countable' fun i ↦ ?_
    have hh : (fun u ↦ (p u).val.1) ⁻¹' {i} = {u | x u ∈ Ico (c u i) (c u i+M.w u i)} := by
      ext u
      exact ⟨fun h ↦ (show (p u).val.1 = i from h) ▸ hs u,
        fun h ↦ (hu u).unique (hs u) h⟩
    rw [hh]
    exact (measurableSet_le (hc i) hx).inter (measurableSet_lt hx ((hc i).add (M.widths i)))
  have hm : Measurable fun u ↦ (p u).val.2 := by
    rw [show (fun u ↦ (p u).val.2) = fun u ↦ x u - c u (p u).val.1 by
      funext u; rw [he,add_sub_cancel_left]]
    exact hx.sub (along hc hi)
  exact hi.prodMk hm

end Canopy
end PMix.Reversal.Figure
