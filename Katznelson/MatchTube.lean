module
public import Katznelson.MatchSign

/-! Uniformly small neighborhoods of all decision walls. No continuity is required of the chosen tie-breaking rule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette Filter Topology

abbrev Duel := {p : Label × Label // p.1 ≠ p.2}

def gap (x : Spin) (d : Duel) :=
  |signed x.val d.val.1 - signed x.val d.val.2|

def tube (r : ℝ) := ⋃ d : Duel, {x : Spin | gap x d ≤ r}

theorem tube_meas (r : ℝ) : MeasurableSet (tube r) := by
  apply MeasurableSet.iUnion
  intro d
  have hc (a : Label) : Continuous (fun x : Spin => signed x.val a) :=
    (direction a).continuous_of_finiteDimensional.comp continuous_subtype_val
  exact (isClosed_le ((hc _).sub (hc _)).abs continuous_const).measurableSet

theorem tube_zero : law (tube 0) = 0 := by
  apply measure_iUnion_null
  intro d
  apply measure_mono_null _ (tie_null d.property)
  exact fun x hx => sub_eq_zero.mp (abs_nonpos_iff.mp hx)

theorem small (ε : ℝ) (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ law.real (tube r) < ε := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Antitone (fun n => tube (a n)) := by
    intro m n h x hx
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hx
    have hk : a n ≤ a m := by unfold a; gcongr
    exact Set.mem_iUnion.mpr ⟨d,le_trans hd hk⟩
  have hz : law (⋂ n, tube (a n)) = 0 := by
    apply measure_mono_null _ tube_zero
    intro x hx
    by_contra h
    have hb (d : Duel) : 0 < gap x d := lt_of_not_ge fun he =>
      h (Set.mem_iUnion.mpr ⟨d,he⟩)
    obtain ⟨n,hn⟩ := (eventually_all.mpr (fun d => ht.eventually (gt_mem_nhds (hb d)))).exists
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx n)
    exact (not_lt.mpr hd) (hn d)
  have hh := tendsto_measure_iInter_atTop (μ:=law)
    (fun n => (tube_meas (a n)).nullMeasurableSet) hd ⟨0,by finiteness⟩
  rw [hz] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨a n,by unfold a; positivity, (ENNReal.toReal_lt_of_lt_ofReal hn)⟩

end Katznelson.Pairing
end
