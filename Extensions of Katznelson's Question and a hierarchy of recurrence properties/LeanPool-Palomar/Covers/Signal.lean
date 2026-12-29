module
public import Covers.Roots

/-! Nonvanishing and the two characters in Lemma 14.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.ShortCover
open Spin

open scoped ComplexConjugate

def A (q : Spin) := z q ^ 6 + conj (w q ^ 14)
def B (q : Spin) := (z q ^ 3 * w q ^ 7).im
def f (q : Spin) : ℝ := (A q).re + B q

theorem f_cont : Continuous f :=
  (Complex.continuous_re.comp ((z_cont.pow 6).add
    (Complex.continuous_conj.comp (w_cont.pow 14)))).add
    (Complex.continuous_im.comp ((z_cont.pow 3).mul (w_cont.pow 7)))

theorem nonzero (q : Spin) (ha : A q = 0) (hb : B q = 0) : False := by
  have he : (z q ^ 3)^2 = (Complex.I * conj (w q ^ 7))^2 := by
    rw [mul_pow,Complex.I_sq,← map_pow,← pow_mul,← pow_mul,neg_one_mul]
    exact eq_neg_of_add_eq_zero_left ha
  have hw : w q ≠ 0 := by
    intro h
    have hz : z q = 0 := by simpa [A,h] using ha
    have t := Spin.unit q
    simp [h,hz] at t
  have hp : 0 < ‖w q ^ 7‖ ^ 2 := pow_pos (norm_pos_iff.mpr (pow_ne_zero 7 hw)) 2
  unfold B at hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
  · rw [e,mul_assoc,mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re] at hb
    linarith
  · rw [e,neg_mul,Complex.neg_im,mul_assoc,mul_comm (conj _),Complex.mul_conj,
      ← Complex.sq_norm,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re] at hb
    linarith

theorem conj_fourteen : conj (E ^ 14) = L := by
  apply mul_right_cancel₀ (show E ^ 14 ≠ 0 by
    have h : E ≠ 0 := by intro t; simpa [t] using period
    exact pow_ne_zero _ h)
  rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,L,← pow_add,period]
  simp [E]

theorem A_next (q : Spin) : A (R*q) = L * A q := by
  rw [A,R,z_rot,w_rot,mul_pow,mul_pow,map_mul,← show E = ch 1 (root 20) by rfl,
    conj_fourteen,A,mul_add]
  rfl

theorem B_next (q : Spin) : B (R*q) = -B q := by
  rw [B,R,z_rot,w_rot,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add]
  change ((E ^ 10) * _).im = _
  rw [halfway,neg_one_mul,Complex.neg_im,B]

theorem f_five (q : Spin) : f (R^5*q) = -f q := by
  have ha (n : ℕ) : A (R^n*q) = L^n * A q := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,A_next,ih,pow_succ',mul_assoc]
  have hb (n : ℕ) : B (R^n*q) = (-1:ℝ)^n * B q := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,B_next,ih,pow_succ',mul_assoc,neg_one_mul]
  rw [f,ha,hb,Lfive,neg_one_mul,Complex.neg_re,f]
  ring

end Katznelson.ShortCover
end
