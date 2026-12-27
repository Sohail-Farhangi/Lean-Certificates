module
public import Revision.Run

/-! The transfer sum converges both almost everywhere and on the entire exceptional orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


variable {a : Plane} (R : Run a)

def Run.cob (x : Torus) := ∑' i, (R.g i (x+a.1) - R.g i x)
def Run.transfer (x : Torus) := ∑' i, R.g i x

theorem budget_sum : Summable budget :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem Run.cont : Continuous R.cob :=
  continuous_tsum (fun i => ((R.g i).continuous.comp (continuous_id.add continuous_const)).sub
    (R.g i).continuous) budget_sum (fun i x => by rw [Real.norm_eq_abs]; exact (R.fix i).step _)

theorem Run.meas : Measurable R.transfer :=
  Measurable.tsum fun i => (R.g i).continuous.measurable

theorem Run.zero (i) : R.g i 0 = 0 := by
  simpa using (R.fix i).previous 0 (by positivity)

theorem Run.all (n : ℕ) : Summable fun i => R.g i (n • a.1) := by
  induction n with
  | zero => simp [R.zero]
  | succ n ih =>
    have h : Summable fun i => R.g i (n • a.1 + a.1) - R.g i (n • a.1) :=
      Summable.of_norm_bounded budget_sum fun i => (R.fix i).step _
    simpa only [succ_nsmul,sub_add_cancel] using h.add ih

theorem Run.ae_summable : ∀ᵐ x ∂circleLaw, Summable fun i => R.g i x := by
  have h : (∑' i, circleLaw {x | R.g i x ≠ 0}) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => (R.fix i).small) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (budget_pos j).le) budget_sum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem h] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi => ?_
  exact of_not_not (hN i (not_lt.mp (mt Finset.mem_range.mpr hi)))

theorem Run.ae_shift :
    ∀ᵐ x ∂circleLaw, R.cob x = R.transfer (x+a.1) - R.transfer x := by
  have ht := (measurePreserving_add_right circleLaw a.1).quasiMeasurePreserving
  filter_upwards [R.ae_summable,ht.ae R.ae_summable] with x hx hy
  exact hy.tsum_sub hx

theorem Run.on_orbit (n : ℕ) :
    R.cob (n • a.1) = R.transfer (n • a.1 + a.1) - R.transfer (n • a.1) := by
  have ht := R.all (n+1)
  rw [succ_nsmul] at ht
  exact ht.tsum_sub (R.all n)

end Katznelson.Square
end
