module
public import Revision.UCAuto

/-! Centered phase tests force the row changes to approach the identity in every congruence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Congruences

variable {A : Register}

theorem divides {f : ℤ → ℤ} (hf : IntegralCentered f) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ t in around, (n:ℤ) ∣ f t := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  let u := fun t => (n:ℝ)⁻¹ * f t
  have h : Tendsto (fun t => (n:ℝ) * (u t - rnd (u t))) around (𝓝 0) := by
    simpa only [mul_zero] using (small_phase (hf.scale (n:ℝ)⁻¹)).const_mul (n:ℝ)
  filter_upwards [h (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1))] with t ht
  have hh : |(n:ℝ) * (u t - rnd (u t))| < 1 := by
    simpa only [Set.mem_preimage,Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  have he : |f t - (n:ℤ)*rnd (u t)| < (1:ℤ) := by
    rw [mul_sub,show (n:ℝ)*u t = f t from mul_inv_cancel_left₀ hn' _] at hh
    exact_mod_cast hh
  exact ⟨rnd (u t),by rw [abs_lt] at he; omega⟩

theorem row_mod (A : Register) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ t in around, Same (A.changeRows t) n := by
  classical
  have hm : ∀ᶠ t in around, ∀ i j, i ≠ j → (n:ℤ) ∣ A.M t i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (divides (f:=fun t => A.M t i j) (A.real i j hij) hn).mono fun _ h _ => h
  filter_upwards [hm] with t ht r
  have hd (i j : A.I) : (n:ℤ) ∣ A.move t r i j - r i j := by
    rw [A.move_at,← Finset.add_sum_erase _ _ (Finset.mem_univ i),A.diag,mul_one,
      add_sub_cancel_left]
    exact Finset.dvd_sum fun l hl => dvd_mul_of_dvd_right (ht l i (mem_erase.mp hl).1) _
  choose v hv using hd
  refine ⟨v,?_⟩
  ext i j
  change A.move t r i j = r i j + n • (v i j)
  rw [nsmul_eq_mul,← hv]
  abel

end Congruences

end RegisterAction

end Katznelson.Lifting
end
