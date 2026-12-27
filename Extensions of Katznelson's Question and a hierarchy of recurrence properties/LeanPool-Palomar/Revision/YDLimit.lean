module
public import Revision.YDStrong
public import Revision.YDLevel
public import Revision.UFApprox

/-! The lower bound passes up inverse limits with a loss depending only on the number of shifts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open scoped ENNReal

theorem limit {Y : Process} {S : Process → Prop} (a : Levels.Approx Y S)
    (ih : ∀ Z, S Z → Strong Z) : Strong Y := by
  intro A ha F hf h0
  have ht : (timesFor F).Finite := hf.image _
  obtain ⟨Z,hz,p,B,hb,h⟩ := Levels.exists_cell a ha ((timesFor F).ncard+2)
  obtain ⟨L,δ,hd,hs⟩ := ih Z hz B hb F hf h0
  refine ⟨L,δ / (((timesFor F).ncard+2:ℕ):ℝ≥0∞),
    ENNReal.div_pos hd.ne' (by finiteness),fun n => ?_⟩
  obtain ⟨k,hk,hl,hc⟩ := hs n
  refine ⟨k,hk,hl,lower (by positivity) (by finiteness) ?_⟩
  rw [conf_eq] at hc ⊢
  exact hc.trans (lift_part_bound p ha ht h (Z.measure_part hb ht _))


end Katznelson.Lifting.Averaging.FinitePattern
end
