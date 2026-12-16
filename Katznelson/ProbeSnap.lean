module
public import Katznelson.ProbeChoice
public import Katznelson.Hamming
public import Katznelson.Freeze

/-! Phase arithmetic and two endpoint errors for snapping the Hamming graph. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

theorem product_dist {x y u v : ℂ} (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) :
    ‖x*y - u*v‖ ≤ ‖x-u‖ + ‖y-v‖ := by
  have h := norm_sub_le (x*y-u*y) (u*v-u*y)
  rw [sub_sub_sub_cancel_right,← sub_mul,← mul_sub,norm_mul,norm_mul,hy,hu,
    mul_one,one_mul,norm_sub_rev v] at h
  exact h

variable {p Q M : ℕ} [NeZero p]
omit [NeZero p] in
@[simp] theorem sig_zero : signal (0 : ZMod p) = 1 := by simp [signal]

theorem sig_int (a : ℤ) : signal (a:ZMod p) = ch a (root p) := by
  simpa using signal_step (0:ZMod p) a

theorem sig_add (x y : ZMod p) : signal (x+y) = signal x * signal y := by
  have h := signal_step x y.val
  rw [← sig_int,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm] at h
  exact h

theorem sig_rev (x y : ZMod p) :
    ‖signal (-x) - signal (-y)‖ = ‖signal x - signal y‖ := by
  rw [← mul_one ‖signal (-x) - signal (-y)‖,← signal_unit (x+y),
    ← norm_mul,sub_mul,← sig_add,← sig_add,neg_add_cancel_left,
    show -y + (x+y) = x by abel,norm_sub_rev]

def snap (Q : ℕ) (u : ZMod p) : ZMod Q := (tuning Q p u.val : ZMod Q)

theorem next_snap [NeZero Q] (hQ : M^2 < Q) (hM : Real.pi ≤ M)
    {x y : ZMod p} {a : ℤ} (h : y-x = (a:ZMod p)) :
    ‖signal (snap Q y - snap Q x) - ch a (root p)‖ ≤ 1/M + 1/(M:ℝ) := by
  have hs (u : ZMod p) : ‖signal (snap Q u) - signal u‖ ≤ 1/(M:ℝ) := by
    have ht := tuned hQ hM p u.val
    rw [← sig_int,← sig_int,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
    exact ht
  rw [← mul_one ‖_ - _‖,← signal_unit (snap Q x),← norm_mul,sub_mul,← sig_add,sub_add_cancel,signal_unit]
  have ht := norm_sub_le_norm_sub_add_norm_sub (signal (snap Q y)) (signal y)
    (ch a (root p)*signal (snap Q x))
  apply ht.trans
  refine add_le_add (hs y) ?_
  have he : signal y = ch a (root p) * signal x := by
    rw [← sig_int,← h,← sig_add,sub_add_cancel]
  rw [he,← mul_sub,norm_mul,ch_norm,one_mul,norm_sub_rev]
  exact hs x

end Katznelson.Probes
end
