module
public import Revision.YDRetain
public import Revision.UFPart

/-! Lifting multiple intersections with a numerical lower bound through a high-density cell. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open scoped ENNReal
variable {Z Y : Process} (p : Levels.Factor Y Z)

theorem lift_part_bound {A : Set Y.Y} (ha : Y.Pos A) {F : Set Time} (hf : F.Finite)
    {B : Set Z.Y} (h : p.High A B (F.ncard+2)) {t : ℤ} (hb : MeasurableSet (Z.Part B F t)) :
    Z.μ (Z.Part B F t) ≤ ((F.ncard+2:ℕ):ℝ≥0∞) * Y.μ (Y.Part A F t) := by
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

  have hm : Y.μ (p.π ⁻¹' C) = Z.μ C := p.mp.measure_preimage hb.nullMeasurableSet
  rw [← hm,show ((F.ncard+2:ℕ):ℝ≥0∞) = (Fintype.card (Option (↥F)):ℝ≥0∞)+1 by
    rw [Fintype.card_option,Set.fintypeCard_eq_ncard]; push_cast; ring]
  refine retain_bound (measure_ne_top _ _) (fun i => Y.R (j i) ⁻¹' A) ?_ ?_
  · intro i
    have hc : ((Fintype.card (Option (↥F)):ℝ≥0∞)+1) = ((F.ncard+2:ℕ):ℝ≥0∞) := by
      rw [Fintype.card_option,Set.fintypeCard_eq_ncard]
      push_cast; ring
    rw [hm,hc]
    exact p.moved ha.1 h hb (j i) (he i)
  intro y hy
  apply Y.mem.mpr
  exact ⟨by simpa [j,Y.zero] using hy none,fun f h' => hy (some ⟨f,h'⟩)⟩



end Katznelson.Lifting.Averaging.FinitePattern
end
