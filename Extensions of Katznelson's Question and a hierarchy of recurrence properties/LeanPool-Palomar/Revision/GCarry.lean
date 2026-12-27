module
public import Revision.GColumn

/-! The second phase window absorbs the first, already fixed, matrix coefficients. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register
variable (A : Register)

def rc (a : ℝ) (j : A.I) (t : ℤ) (i : A.I) := rnd (a * A.col j t i)

theorem rc_add (a : ℝ) (j : A.I) :
    ∀ᶠ t in around, ∀ᶠ s in around, ∀ i,
      A.rc a j (t+s) i = A.rc a j t i + ∑ k, A.M t i k * A.rc a j s k := by
  have h : ∀ᶠ t in around, ∀ i, |a * A.col j t i - A.rc a j t i| < 1/4 :=
    eventually_all.mpr fun i => Witness.Near.test (A.col_phase j i a) (by norm_num)
  filter_upwards [A.col_add j,h] with t ht he
  rw [eventually_all]
  intro i
  have hs : Tendsto (fun s => ∑ k, (A.M t i k : ℝ) *
      (a * A.col j s k - A.rc a j s k)) around (𝓝 0) := by
    simpa only [rc,mul_zero,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ =>
        (small_phase (A.col_phase j k a)).const_mul (A.M t i k : ℝ))
  filter_upwards [ht,hs.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))] with s hu hv
  apply exact_rnd
  rw [hu]
  push_cast
  have hz := (abs_add_le (a * A.col j t i - A.rc a j t i)
    (∑ k, (A.M t i k : ℝ) * (a * A.col j s k - A.rc a j s k))).trans_lt
      ((add_lt_add (he i) hv).trans_le (by norm_num : (1/4:ℝ)+1/4 ≤ 1/2))
  convert hz using 2
  simp only [mul_add,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  simp_rw [← mul_assoc, mul_comm a (A.M t i _ : ℝ)]
  ring

end Register

end Katznelson.Expressions
end
