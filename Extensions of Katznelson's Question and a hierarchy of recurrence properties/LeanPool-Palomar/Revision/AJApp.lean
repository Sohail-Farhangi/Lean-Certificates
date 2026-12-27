module
public import Revision.AJRead
public import Revision.AJLimit

/-! Approximation by continuous signals in the first marginal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process} [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]
omit [MetrizableSpace Z.Y] in
theorem signal_of_cont (g : Z.Y → ℂ) (h : Continuous g) : ∃ a : Signal Z, a.val = g := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨⟨g,h.measurable,⟨c,fun y => hc y (Set.mem_univ _)⟩⟩,rfl⟩

theorem app (a : Signal Z) {δ : ℝ} (hd : 0 < δ) :
    ∃ g : Signal Z, Continuous g.val ∧ (∫ y, ‖a y - g y‖ ∂Z.μ) ≤ δ := by
  obtain ⟨g,_,hi,hg,_⟩ := ((a.mem 1).integrable le_rfl).exists_hasCompactSupport_integral_sub_le hd
  obtain ⟨s,rfl⟩ := signal_of_cont g hg
  exact ⟨s,hg,hi⟩

omit [MetrizableSpace Z.Y] [BorelSpace Z.Y] in
theorem read_amp (w : Word Z) (g : Path Z → ℂ) (hg : Continuous g) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ‖g z * read w z‖ ≤ c := by
  obtain ⟨a,ha,h⟩ := bounded w
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hn : 0 < max 1 b := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨max 1 b*a,mul_pos hn ha,fun z =>
    (norm_mul _ _).trans_le (mul_le_mul ((hb z (Set.mem_univ _)).trans (le_max_right _ _))
      (h z) (norm_nonneg _) hn.le)⟩

end Joining

end Katznelson.Lifting.Averaging
end
