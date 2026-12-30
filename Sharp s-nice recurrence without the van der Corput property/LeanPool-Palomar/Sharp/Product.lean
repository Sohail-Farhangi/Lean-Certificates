module

public import Sharp.Digits
public import Sharp.Factor

/-! # Finite Riesz products and their Fourier recursion -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

def polyHat (f : Torus → ℝ) (r : ℤ) := ∫ x, charT (-r) x * (f x:ℂ) ∂haarT

theorem poly_step {L : ℕ} {a : ℤ → ℝ} (ha : Factor L a) {f : Torus → ℝ}
    (hf : Continuous f) (H r : ℤ) :
    polyHat (fun x => f x * synth L a (H • x)) r =
      ∑ k ∈ band L, (a k:ℂ) * polyHat f (r-k*H) := by
  have e (x : Torus) : charT (-r) x * ((f x * synth L a (H • x) : ℝ):ℂ) =
      ∑ k ∈ band L, (a k:ℂ) * (charT (-(r-k*H)) x * (f x:ℂ)) := by
    rw [Complex.ofReal_mul,synth_eq _ ha.even,series,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [show -(r-k*H) = -r+k*H by ring, charT_plus,charT_mul]
    ring
  simp only [polyHat,e]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro k _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact HasCompactSupport.of_compactSpace _

theorem polyHat_one (r : ℤ) : polyHat (fun _ => 1) r = if r = 0 then 1 else 0 := by
  simp only [polyHat,Complex.ofReal_one,mul_one,haar_char,neg_eq_zero]

theorem Factor.fourier {L : ℕ} {a : ℤ → ℝ} (ha : Factor L a) (r : ℤ) :
    polyHat (synth L a) r = if r ∈ band L then (a r:ℂ) else 0 := by
  have h := poly_step ha (f := fun _ => 1) continuous_const 1 r
  simpa only [one_zsmul,one_mul,mul_one,polyHat_one,sub_eq_zero,mul_ite,mul_zero,
    sum_ite_eq] using h

def partialProd (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) (x : Torus) :=
  ∏ i ∈ range m, synth (L i) (a i) ((H i:ℤ) • x)

@[fun_prop] theorem partialProd_cont (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) :
    Continuous (partialProd L H a m) := by unfold partialProd; fun_prop

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

theorem partialProd_pos (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (x : Torus) :
    0 < partialProd L H a m x := prod_pos fun i _ => (ha i).pos _

theorem partialProd_even (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) (x : Torus) :
    partialProd L H a m (-x) = partialProd L H a m x := by simp only [partialProd,smul_neg,synth_even]

theorem partialProd_rec (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (r : ℤ) :
    polyHat (partialProd L H a (m+1)) r =
      ∑ k ∈ band (L m), (a m k:ℂ) * polyHat (partialProd L H a m) (r-k*H m) := by
  rw [← poly_step (ha m) (partialProd_cont ..)]
  congr 1
  ext x
  simp only [partialProd,prod_range_succ]


theorem partialProd_support (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (r : ℤ)
    (hr : polyHat (partialProd L H a m) r ≠ 0) :
    ∃ e, BoundedDigits L e ∧ value H m e = r := by
  induction m generalizing r with
  | zero =>
    have e : r = 0 := by
      by_contra hn
      rw [show partialProd L H a 0 = fun _ => 1 by ext; simp [partialProd],
        polyHat_one, ite_eq_right hn] at hr
      exact hr rfl
    exact ⟨fun _ => 0,by intro i; simp,by simp [value,e]⟩
  | succ m ih =>
    rw [partialProd_rec ha] at hr
    obtain ⟨k,hk,he⟩ := exists_ne_zero_of_sum_ne_zero hr
    obtain ⟨e,hb,hv⟩ := ih _ (right_ne_zero_of_mul he)
    exact ⟨Function.update e m k,digit_update hb hk,by
      rw [value_succ,value_update,Function.update_self,hv]; ring⟩

def coeffProd (a : ℕ → ℤ → ℝ) (e : ℕ → ℤ) (m : ℕ) : ℂ := ∏ i ∈ range m, (a i (e i):ℂ)

theorem partialProd_eval (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {e : ℕ → ℤ} (he : BoundedDigits L e) (m : ℕ) :
    polyHat (partialProd L H a m) (value H m e) = coeffProd a e m := by
  induction m with
  | zero =>
    rw [show partialProd L H a 0 = fun _ => 1 by ext; simp [partialProd], polyHat_one]
    simp [value,coeffProd]
  | succ m ih =>
    rw [partialProd_rec ha, sum_eq_single_of_mem (e m) (in_band.mpr (he m))]
    · rw [value_succ,add_sub_cancel_right,ih]
      unfold coeffProd
      rw [prod_range_succ,mul_comm]
    intro k hk hne
    by_contra hn
    obtain ⟨f,hf,hv⟩ := partialProd_support ha H m _ (right_ne_zero_of_mul hn)
    have hv' : value H (m+1) (Function.update f m k) = value H (m+1) e := by
      rw [value_succ, value_update, Function.update_self,hv,sub_add_cancel]
    have h' := last_digit h (digit_update hf hk) he hv'
    rw [Function.update_self] at h'
    exact hne h'

theorem partialProd_init (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) :
    polyHat (partialProd L H a m) 0 = 1 := by
  have he : BoundedDigits L (fun _ => 0) := by intro i; simp
  simpa [value,coeffProd,fun i => (ha i).init] using partialProd_eval ha h he m

end Sharp
