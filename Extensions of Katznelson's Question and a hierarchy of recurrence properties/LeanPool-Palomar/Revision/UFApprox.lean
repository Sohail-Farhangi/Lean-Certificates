module
public import Revision.UFPart

/-! Measure-algebra approximation produces a positive, uniformly high-density cell. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



namespace Levels
open scoped ENNReal
variable {Y : Process} {S : Process → Prop}

def Approx (Y : Process) (S : Process → Prop) :=
  ∀ A, MeasurableSet A → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ Z, S Z ∧ ∃ (p : Factor Y Z) (B : Set Z.Y), MeasurableSet B ∧
      Y.μ (p.π ⁻¹' B \ A) < ε ∧ Y.μ (A \ p.π ⁻¹' B) < ε

theorem exists_cell (h : Approx Y S) {A} (ha : Y.Pos A) (n : ℕ) :
    ∃ Z, S Z ∧ ∃ (p : Factor Y Z) (B : Set Z.Y), Z.Pos B ∧ p.High A B n := by
  let ε : ℝ≥0∞ := Y.μ A / ((n : ℝ≥0∞) + 1)
  have hp : 0 < ε := ENNReal.div_pos ha.2.ne' (by finiteness)
  obtain ⟨Z,hz,p,B,hb,hc,he⟩ := h A ha.1 ε hp
  refine ⟨Z,hz,p,p.cell hb ?_⟩
  by_contra! hx
  have ht : ε ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) (by positivity)
  have hf : (n : ℝ≥0∞) * ε ≠ ∞ := ENNReal.mul_ne_top (by finiteness) ht
  have hl : Y.μ (p.π ⁻¹' B) ≤ n * ε := by
    rw [p.mp.measure_preimage hb.nullMeasurableSet]
    exact hx.trans (by gcongr)
  apply (lt_irrefl (Y.μ A))
  calc
    _ ≤ Y.μ ((p.π ⁻¹' B) ∪ (A \ p.π ⁻¹' B)) := measure_mono (by grind)
    _ ≤ Y.μ (p.π ⁻¹' B) + Y.μ (A \ p.π ⁻¹' B) := measure_union_le _ _
    _ ≤ (n:ℝ≥0∞) * ε + Y.μ (A \ p.π ⁻¹' B) := by gcongr
    _ < (n:ℝ≥0∞) * ε + ε := ENNReal.add_lt_add_left hf he
    _ = ((n:ℝ≥0∞)+1) * ε := by rw [add_mul,one_mul]
    _ = Y.μ A := ENNReal.mul_div_cancel (by positivity) (by finiteness)

end Levels

end Katznelson.Lifting
end
