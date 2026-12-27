module
public import Revision.UNFirst

/-! Approximate an earlier small element by powers of a later one with a nearby normalized direction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace LinearTests
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]

def ray (x : E) := ‖x - 1‖⁻¹ • (x - 1)

theorem ray_unit {x : E} (hx : 0 < ‖x-1‖) : ‖ray x‖ = 1 := by
  rw [ray,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']

theorem recover {x : E} (hx : 0 < ‖x-1‖) : ‖x-1‖ • ray x = x-1 :=
  smul_inv_smul₀ hx.ne' _

theorem scaled {x y : E} (hx : 0 < ‖x-1‖) (hy : 0 < ‖y-1‖) (m : ℕ)
    (hm : m*‖y-1‖ ≤ ‖x-1‖) (h : ‖ray x - ray y‖ ≤ 1/8) :
    ‖(x - 1) - m • (y - 1)‖ ≤ ‖x-1‖/8 + (‖x-1‖-m*‖y-1‖) := by
  have he : x-1-m • (y-1) =
      ‖x-1‖ • (ray x-ray y) + (‖x-1‖-(m:ℝ)*‖y-1‖) • ray y := by
    rw [smul_sub ‖x-1‖,sub_smul,mul_smul,recover hx,recover hy,Nat.cast_smul_eq_nsmul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,ray_unit hy,Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hm),mul_one]
  linarith [mul_le_mul_of_nonneg_left h hx.le]

theorem approximate {x y : E} (hx : 0 < ‖x-1‖) (hy : 0 < ‖y-1‖)
    (hsmall : ‖x-1‖ < 1/8) (hsep : ‖y-1‖ < ‖x-1‖/8)
    (hp : ∀ m : ℕ, ‖y^m‖ ≤ 1) (h : ‖ray x-ray y‖ ≤ 1/8) :
    ∃ m : ℕ, ‖x-y^m‖ < ‖x-1‖/2 := by
  let m := ⌊‖x-1‖/‖y-1‖⌋₊
  have hm : m*‖y-1‖ ≤ ‖x-1‖ :=
    (le_div_iff₀ hy).mp (Nat.floor_le (div_nonneg hx.le hy.le))
  have hm' : ‖x-1‖ < (m+1:ℝ)*‖y-1‖ :=
    (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)
  refine ⟨m,?_⟩
  have he := norm_sub_le_of_le (scaled hx hy m hm h) (first_order hp m).2
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
  refine he.trans_lt ?_
  have h₁ : (m*‖y-1‖)^2 ≤ ‖x-1‖^2 := by gcongr
  nlinarith


variable [ProperSpace E]

theorem gap (S : Set E) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ x : E, (∀ m : ℕ, ‖x^m‖ ≤ 1) → ‖x-1‖ < ε →
        (∀ z ∈ S, ‖x-1‖ ≤ ‖x-z‖) →
        (∀ m : ℕ, ∃ z ∈ S, ‖x^m-z‖ < ε) → x = 1 := by
  by_contra! h
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  choose x hp hx hs hh hn using fun n => h (e n) (by unfold e; positivity)
  have hpos (n : ℕ) : 0 < ‖x n-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hn n))
  have hsp (n : ℕ) : ray (x n) ∈ Metric.sphere (0:E) 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using ray_unit (hpos n)
  obtain ⟨u,_,φ,hφ,hu⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq hsp
  have he : Tendsto (e ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hdist : ∀ᶠ n in atTop, dist (ray (x (φ n))) u < 1/16 :=
    hu.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/16))
  obtain ⟨i,hi,hu'⟩ := ((he.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1/8))).and hdist).exists
  obtain ⟨j,hj,hv'⟩ := ((he.eventually (gt_mem_nhds (show (0:ℝ) < ‖x (φ i)-1‖/8
    from by have := hpos (φ i); positivity))).and hdist).exists
  change e (φ i) < 1/8 at hi
  change e (φ j) < ‖x (φ i)-1‖/8 at hj
  have hnear : ‖ray (x (φ i)) - ray (x (φ j))‖ ≤ 1/8 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (ray (x (φ i))) (ray (x (φ j))) u]
  obtain ⟨m,hm⟩ := approximate (hpos _) (hpos _) ((hx _).trans hi)
    ((hx _).trans hj) (hp _) hnear
  obtain ⟨z,hz,hz'⟩ := hh (φ j) m
  have hb := norm_add_le (x (φ i)-x (φ j)^m) (x (φ j)^m-z)
  rw [sub_add_sub_cancel] at hb
  linarith [hs (φ i) z hz,hpos (φ i)]


end LinearTests

end Katznelson.Expressions
end
