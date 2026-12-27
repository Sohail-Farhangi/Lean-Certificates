module
public import Revision.EHClock
public import Revision.EHTail

/-! Product with a finite clock costs zero entropy rate. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting
theorem clock_zero (m : ℕ) [NeZero m] {Z : Process} (hz : ZeroEntropy Z) :
    ZeroEntropy (clock m Z) := by
  intro A _ _ _ _ g hg ε he
  let p := fun (x : Z.Y) (j : ZMod m) => g (x,j)
  have hp : Measurable p := Measurable.of_eval fun i =>
    hg.comp (measurable_id.prodMk measurable_const)
  have hε := half_pos he
  let L := observableEntropy (clock m Z).μ (fun z => z.2)
  filter_upwards [hz p hp _ hε,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (L / (ε/2)))] with n hn hd
  have hh : info (clock m Z) g n ≤ info Z p n + L := clock_info hg n
  linarith [(div_le_iff₀ hε).mp hd]

end Katznelson.TailBound
end
