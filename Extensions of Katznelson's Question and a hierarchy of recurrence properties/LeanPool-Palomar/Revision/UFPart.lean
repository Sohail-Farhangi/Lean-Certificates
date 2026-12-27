module
public import Revision.UFShift
public import Revision.UFRetain

/-! Lifting a positive multiple intersection of arbitrarily small measure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Levels.Factor
open scoped ENNReal
variable {Z Y : Process} (p : Factor Y Z)

theorem lift_part {A : Set Y.Y} (ha : Y.Pos A) {F : Set Time} (hf : F.Finite)
    {B : Set Z.Y} (h : p.High A B (F.ncard+2)) {t : ℤ} (hb : Z.Pos (Z.Part B F t)) :
    Y.Pos (Y.Part A F t) := by
  let _ : Fintype (↥F) := hf.fintype
  let C := Z.Part B F t
  let j : Option (↥F) → ℤ
    | none => 0
    | some f => f.val t
  have he (i) : C ⊆ Z.R (j i) ⁻¹' B := by
    intro z hz
    cases i with
    | none => simpa [j,Z.zero] using (Z.mem.mp hz).1
    | some f => exact (Z.mem.mp hz).2 f.val f.property

  have hm : Y.μ (p.π ⁻¹' C) = Z.μ C := p.mp.measure_preimage hb.1.nullMeasurableSet
  have hi : 0 < Y.μ (p.π ⁻¹' C) := by rw [hm]; exact hb.2
  refine ⟨Y.measure_part ha hf t,retain hi (measure_ne_top _ _)
    (fun i => Y.R (j i) ⁻¹' A) ?_ ?_⟩
  · intro i
    have hc : ((Fintype.card (Option (↥F)):ℝ≥0∞)+1) = ((F.ncard+2:ℕ):ℝ≥0∞) := by
      rw [Fintype.card_option,Set.fintypeCard_eq_ncard]
      push_cast; ring
    rw [hm,hc]
    exact p.moved ha.1 h hb.1 (j i) (he i)
  intro y hy
  apply Y.mem.mpr
  exact ⟨by simpa [j,Y.zero] using hy none,fun f h' => hy (some ⟨f,h'⟩)⟩

end Levels.Factor

end Katznelson.Lifting
end
