module

public import Sharp.Circle

/-! # Finite real, even trigonometric polynomials -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

def band (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)

@[simp] theorem in_band {k : ℤ} {m : ℕ} : k ∈ band m ↔ k.natAbs ≤ m := by
  rw [band,mem_Icc]
  omega

@[simp] theorem band_neg {k : ℤ} {m : ℕ} : -k ∈ band m ↔ k ∈ band m := by simp

@[simp] theorem zero_in_band (m : ℕ) : (0:ℤ) ∈ band m := by simp

theorem band_card (m : ℕ) : #(band m) = 2*m+1 := by rw [band,Int.card_Icc]; omega

theorem band_sum_neg {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    (∑ k ∈ band m, f (-k)) = ∑ k ∈ band m, f k :=
  sum_nbij' (fun i => -i) (fun i => -i) (fun _ h => band_neg.mpr h)
    (fun _ h => band_neg.mpr h) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

def series (L : ℕ) (a : ℤ → ℝ) (x : Torus) := ∑ k ∈ band L, (a k:ℂ)*charT k x
def synth (L : ℕ) (a : ℤ → ℝ) (x : Torus) := (series L a x).re

@[fun_prop] theorem series_cont (L : ℕ) (a : ℤ → ℝ) : Continuous (series L a) := by
  unfold series; fun_prop

@[fun_prop] theorem synth_cont (L : ℕ) (a : ℤ → ℝ) : Continuous (synth L a) :=
  Complex.continuous_re.comp (series_cont L a)

theorem synth_even (L : ℕ) (a : ℤ → ℝ) (x : Torus) : synth L a (-x) = synth L a x := by
  simp only [synth, series, charT_neg_arg, charT_neg,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]

theorem synth_eq (L : ℕ) {a : ℤ → ℝ} (ha : ∀ k, a (-k) = a k) (x : Torus) :
    (synth L a x:ℂ) = series L a x := by
  apply Complex.conj_eq_iff_re.mp
  unfold series
  rw [map_sum,← band_sum_neg L (fun k => (a k:ℂ)*charT k x)]
  apply sum_congr rfl
  intro k _
  rw [map_mul,Complex.conj_ofReal, ha,charT_neg]

def flat (m Q : ℕ) (k : ℤ) : ℝ :=
  (∑ i ∈ band m, if k-i ∈ band (m+Q) then (1:ℝ) else 0) / #(band m)

theorem flat_even (m Q : ℕ) (k : ℤ) : flat m Q (-k) = flat m Q k := by
  unfold flat
  rw [← band_sum_neg m (fun i => if k-i ∈ band (m+Q) then (1:ℝ) else 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [show -k-i = -(k- -i) by omega,band_neg]

theorem flat_one (m Q : ℕ) (k : ℤ) (hk : k.natAbs ≤ Q) : flat m Q k = 1 := by
  have h (i : ℤ) (hi : i ∈ band m) : k-i ∈ band (m+Q) := by
    rw [in_band] at hi ⊢; omega
  unfold flat
  rw [sum_congr rfl (fun i hi => ite_eq_left (h i hi) (e := (0:ℝ)) (t := 1))]
  rw [sum_const,nsmul_eq_mul,mul_one,div_self]
  rw [band_card]; positivity


def wave (m : ℕ) (x : Torus) := ∑ i ∈ band m, charT i x

theorem wave_real (m : ℕ) (x : Torus) : ↑(wave m x).re = wave m x := by
  apply Complex.conj_eq_iff_re.mp
  unfold wave
  rw [map_sum]
  simp_rw [← charT_neg]
  exact band_sum_neg m (fun k => charT k x)

theorem flat_expand (m Q : ℕ) (x : Torus) :
    series (2*m+Q) (flat m Q) x = wave m x * wave (m+Q) x / #(band m) := by
  unfold series flat wave
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, apply_ite
    Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,div_mul_eq_mul_div, sum_mul, ite_mul,
    one_mul,zero_mul,← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,mul_sum]
  rw [in_band] at hi
  apply sum_nbij' (fun k => k-i) (fun j => i+j)
  · intro k hk; exact (mem_filter.mp hk).2
  · intro j hj
    simp only [mem_filter,in_band] at hj ⊢
    omega
  · intro k _; omega
  · intro j _; omega
  · intro k _
    rw [← charT_plus,show i+(k-i) = k by omega]


theorem wave_change (m Q : ℕ) (x : Torus) :
    |(wave (m+Q) x).re - (wave m x).re| ≤ 2*(Q:ℝ) := by
  have hs : band m ⊆ band (m+Q) :=
    fun i hi => in_band.mpr ((in_band.mp hi).trans (by omega))
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  unfold wave
  rw [← sum_sdiff hs, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  simp only [norm_charT, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hs, band_card]
  exact_mod_cast (by omega : 2*(m+Q)+1 - (2*m+1) ≤ 2*Q)

theorem flat_lower (m Q : ℕ) (x : Torus) :
    -((Q:ℝ)^2 / (2*m+1)) ≤ synth (2*m+Q) (flat m Q) x := by
  have h := wave_change m Q x
  have h2 : ((wave (m+Q) x).re - (wave m x).re)^2 ≤ (2*(Q:ℝ))^2 := by
    rw [← sq_abs (_-_)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have e : synth (2*m+Q) (flat m Q) x =
      (wave m x).re * (wave (m+Q) x).re / #(band m) := by
    apply Complex.ofReal_injective
    rw [synth_eq _ (flat_even _ _),flat_expand]
    push_cast
    rw [wave_real,wave_real]
  rw [e, band_card, Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← neg_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg ((wave (m+Q) x).re + (wave m x).re)]

theorem synth_translate (L : ℕ) (a : ℤ → ℝ) (t x : Torus) :
    synth L (fun k => a k * (charT k t).re) x =
      (synth L a (x+t) + synth L a (x+ -t))/2 := by
  have h (k : ℤ) :
      ((a k * (charT k t).re : ℝ):ℂ) * charT k x =
      (a k * charT k (x+t) + a k * charT k (x+ -t)) / 2 := by
    simp only [charT_add_arg, charT_neg_arg,charT_neg,Complex.ofReal_mul]
    have h' := Complex.add_conj (charT k t)
    push_cast at h'
    linear_combination -(a k:ℂ) * charT k x / 2 * h'
  simp only [synth,series,h,← sum_div,sum_add_distrib,Complex.div_ofNat_re,Complex.add_re]

end Sharp
