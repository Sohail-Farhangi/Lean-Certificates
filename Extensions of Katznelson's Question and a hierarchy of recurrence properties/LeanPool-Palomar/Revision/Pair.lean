module
public import Revision.Height

/-! Two complex coordinates, including at the zeros of the first. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open scoped Quaternion
open Spin

variable {G : Type} [Group G] {M : ℕ} {c : G} {u : G → ℂ}

def spare (c : G) (u : G → ℂ) (M : ℕ) (θ : ℝ) (x : G) :=
  (amplitude (u x) : ℂ) * ch 1 ((θ * -timer c u M x : ℝ) : Torus)

theorem spare_cont [TopologicalSpace G] [ContinuousMul G]
    (hu : Continuous u) (c : G) (M : ℕ) (θ : ℝ) : Continuous (spare c u M θ) := by
  have hh := timer_cont hu c M
  have ha : Continuous (fun x => amplitude (u x)) :=
    (continuous_const.sub hu.norm).max continuous_const
  exact (Complex.continuous_ofReal.comp ha).mul
    ((ch_cont _).comp (AddCircle.continuous_mk' _ |>.comp (continuous_const.mul hh.neg)))

theorem spare_move (θ : ℝ) (x : G) (h : ∃ i < M, 1 ≤ ‖u (c^i*x)‖) :
    ‖spare c u M θ (c*x) - ch 1 (θ : Torus) * spare c u M θ x‖ ≤
      ‖u (c*x) - ch 1 (θ : Torus) * u x‖ := by
  have he : ch 1 (θ : Torus) * spare c u M θ x = (amplitude (u x):ℂ) *
      ch 1 ((θ * -timer c u M (c*x) : ℝ) : Torus) := by
    by_cases ha : amplitude (u x) = 0
    · simp [spare,ha]
    rw [clock x h ha,mul_add,mul_one,AddCircle.coe_add,ch_add',spare]
    ring
  rw [he,spare,← sub_mul,norm_mul,ch_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [norm_mul,ch_norm,one_mul] using abs_norm_sub_norm_le (u (c*x)) (ch 1 (θ:Torus)*u x)

def pair (c : G) (u : G → ℂ) (M : ℕ) (θ : ℝ) (x : G) :=
  joinQ (u x) (spare c u M θ x)

theorem pair_bound (c : G) (u : G → ℂ) (M : ℕ) (θ : ℝ) (x : G) :
    1/4 ≤ ‖pair c u M θ x‖ := by
  have hs : 0 ≤ amplitude (u x) := le_max_right _ _
  have he := joinQ_norm (u x) (spare c u M θ x)
  have he' : ‖spare c u M θ x‖ = amplitude (u x) := by
    rw [spare,norm_mul,ch_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hs]
  rw [he'] at he
  have hh : 1/2 - ‖u x‖ ≤ amplitude (u x) := le_max_left _ _
  change 1/4 ≤ ‖joinQ (u x) (spare c u M θ x)‖
  nlinarith [norm_nonneg (joinQ (u x) (spare c u M θ x)),sq_nonneg (‖u x‖ - amplitude (u x))]

theorem pair_move (θ : ℝ) (x : G) (h : ∃ i < M, 1 ≤ ‖u (c^i*x)‖) :
    ‖pair c u M θ (c*x) - (rot (θ : Torus)).val * pair c u M θ x‖ ≤
      2*‖u (c*x) - ch 1 (θ : Torus)*u x‖ := by
  have hs := spare_move θ x h
  have rotval : (rot (θ:Torus)).val = (ch 1 (θ:Torus) : ℍ) := by simp [rot,ch]
  rw [pair,pair,rotval,← joinQ_mul]
  have sub (a b d e : ℂ) : joinQ a b - joinQ d e = joinQ (a-d) (b-e) := rfl
  rw [sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [joinQ_norm]
  nlinarith [norm_nonneg (spare c u M θ (c*x) - ch 1 (θ:Torus)*spare c u M θ x)]

end Katznelson.CentralShift
end
