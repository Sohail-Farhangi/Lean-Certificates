module
public import Revision.UFCell

/-! The conditional loss bound at each translated time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Levels.Factor
open scoped ENNReal
variable {Z Y : Process} (p : Factor Y Z)

theorem moved {A : Set Y.Y} (ha : MeasurableSet A) {B : Set Z.Y} {n : ℕ}
    (h : p.High A B n) {C : Set Z.Y} (hc : MeasurableSet C) (j : ℤ)
    (hs : C ⊆ Z.R j ⁻¹' B) :
    (n : ℝ≥0∞) * Y.μ (p.π ⁻¹' C \ Y.R j ⁻¹' A) ≤ Z.μ C := by
  let D := Z.R (-j) ⁻¹' C
  have hd : MeasurableSet D := (Z.mp (-j)).measurable hc
  have he : D ⊆ B := by
    intro z hz
    have hh := hs hz
    change Z.R j (Z.R (-j) z) ∈ B at hh
    simpa only [← Z.add,add_neg_cancel,Z.zero] using hh
  have hx : p.π ⁻¹' C \ Y.R j ⁻¹' A =ᵐ[Y.μ] Y.R j ⁻¹' (p.π ⁻¹' D \ A) := by
    filter_upwards [p.eq j] with y hy
    apply propext
    simp only [Set.mem_sdiff,Set.mem_preimage,D,hy,← Z.add,neg_add_cancel,Z.zero]
  rw [measure_congr hx,(Y.mp j).measure_preimage
    (((p.mp.measurable hd).diff ha).nullMeasurableSet)]
  exact (h D hd he).trans_eq ((Z.mp (-j)).measure_preimage hc.nullMeasurableSet)
end Levels.Factor

end Katznelson.Lifting
end
