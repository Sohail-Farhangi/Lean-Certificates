module

public import RankOne.Trial
public import RankOne.Data

/-!
# Rounding a column to a single offset

The nonnegative drops of a decreasing residual have total mass at most
one. When their squared mass is close to one, a single drop carries most
of the mass. Multiplying the residual polynomial by 1 − z makes its
coefficients telescope. This controls the bias independently of the
number of labels. The resulting error can be summed over all columns.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open Finset
open scoped BigOperators

variable {M : ℕ} {p δ : ℝ}

def energy (M : ℕ) (u : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range M, ‖u i‖^2

def Fits (M : ℕ) (p δ : ℝ) (u : ℕ → ℂ) : Prop :=
  ∃ (R : ℕ → ℝ) (t : ℝ), Decreasing M R ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (∑ i ∈ range M, ‖u i - (↑(t * centered p R i) : ℂ)‖) ≤ δ

lemma poly_sub (M : ℕ) (u v : ℕ → ℂ) (z : ℂ) :
    poly M u z - poly M v z = poly M (fun i ↦ u i - v i) z := by
  simp [poly, sub_mul, sum_sub_distrib]

lemma poly_le (u : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly M u z‖ ≤ ∑ i ∈ range M, ‖u i‖ := by
  unfold poly
  apply (norm_sum_le _ _).trans
  simp [hz]

lemma poly_single {b : ℕ} (hb : b < M) (z : ℂ) :
    poly M (fun i ↦ if i = b then 1 else 0) z = z^b := by
  simp [poly,ite_mul,hb]

/-- A nonnegative decreasing coefficient sequence has first difference
of total variation at most twice its initial value. -/
lemma poly_monotone (D : ℕ → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hdec : ∀ i < M, D (i+1) ≤ D i) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1-z) * poly M (fun i ↦ (D i : ℂ)) z‖ ≤ 2*D 0 := by
  have h (n : ℕ) (hn : n ≤ M) :
      ‖(1-z) * poly n (fun i ↦ (D i : ℂ)) z + (D n : ℂ)*z^n‖ ≤ 2*D 0 - D n := by
    induction n with
    | zero =>
      simp [poly, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd 0)]
      linarith
    | succ n ih =>
      have he :
          (1-z)*poly (n+1) (fun i ↦ (D i : ℂ)) z + (D (n+1) : ℂ)*z^(n+1) =
          ((1-z)*poly n (fun i ↦ (D i : ℂ)) z + (D n : ℂ)*z^n)
            + ((D (n+1) : ℂ) - D n)*z^(n+1) := by
        simp only [poly,sum_range_succ,pow_succ]
        ring
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_pow,hz,one_pow,mul_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hdec n hn))]
      linarith [ih (by omega)]
  have hh := norm_sub_le ((1-z)*poly M (fun i ↦ (D i : ℂ)) z + (D M : ℂ)*z^M) ((D M : ℂ)*z^M)
  rw [add_sub_cancel_right,norm_mul (D M : ℂ),norm_pow,hz,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hd M)] at hh
  linarith [h M le_rfl]

lemma round_mass (hM : 0 < M) (X : ℕ → ℝ) (hx : ∀ i < M, 0 ≤ X i)
    (hs : (∑ i ∈ range M, X i) ≤ 1) :
    ∃ b < M, (∑ i ∈ range M, ‖(if i = b then (1:ℂ) else 0) - X i‖) ≤
      2*(1 - ∑ i ∈ range M, X i ^ 2) := by
  classical
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range M) X (nonempty_range_iff.mpr hM.ne')
  have hb0 := hx b (mem_range.mp hb)
  have hb1 := (single_le_sum (f := X) (fun i h ↦ hx i (mem_range.mp h)) hb).trans hs
  have hen : (∑ i ∈ range M, X i ^ 2) ≤ X b := by
    calc
      _ ≤ ∑ i ∈ range M, X b * X i := sum_le_sum fun i hi ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax i hi) (hx i (mem_range.mp hi))
      _ = X b * (∑ i ∈ range M, X i) := (mul_sum _ _ _).symm
      _ ≤ X b := mul_le_of_le_one_right hb0 hs
  refine ⟨b,mem_range.mp hb,?_⟩
  have ht (i) (hi : i ∈ range M) :
      ‖(if i = b then (1:ℂ) else 0) - X i‖ =
        X i + if i = b then 1-2*X b else 0 := by
    by_cases he : i = b
    · subst i
      simp only [ite_true,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb1)]
      linarith
    · simp [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx i (mem_range.mp hi))]
  rw [sum_congr rfl ht, sum_add_distrib, sum_ite_eq' _ b]
  rw [ite_eq_left hb]
  linarith

lemma energy_cost (hδ : δ < 1/20) (hp : 0 < p) (hpd : p ≤ δ) (hmp : M*p^2 ≤ δ)
    {u : ℕ → ℂ} (X D : ℕ → ℝ)
    (hx : ∀ i < M, 0 ≤ X i ∧ X i ≤ 1) (hd : ∀ i, 0 ≤ D i ∧ D i ≤ p)
    (ha : (∑ i ∈ range M, ‖u i - ((X i - D i : ℝ) : ℂ)‖) ≤ δ) :
    energy M u ≤ (∑ i ∈ range M, X i^2) + 4*δ := by
  let e := fun i ↦ ‖u i - ((X i - D i : ℝ) : ℂ)‖
  have point (i) (hi : i ∈ range M) :
      ‖u i‖^2 ≤ X i^2 + p^2 + 3*e i := by
    have a := hx i (mem_range.mp hi)
    have b := hd i
    have hi' : |X i-D i| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have he : e i ≤ δ :=
      (single_le_sum (f := e) (fun i _ ↦ norm_nonneg _) hi).trans ha
    have hu : ‖u i‖ ≤ e i + |X i - D i| := by
      simpa only [e,Complex.norm_real,Real.norm_eq_abs,sub_add_cancel] using
        norm_add_le (u i - ((X i - D i : ℝ) : ℂ)) ((X i - D i : ℝ) : ℂ)
    have he' : 0 ≤ e i := norm_nonneg _
    have hh : ‖u i‖^2 - |X i-D i|^2 ≤ 3*e i := by
      rw [sq_sub_sq]
      calc
        _ ≤ (‖u i‖ + |X i-D i|) * e i := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he'
    rw [sq_abs] at hh
    nlinarith [mul_nonneg a.1 b.1, pow_le_pow_left₀ b.1 b.2 2]
  have hsum := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hsum
  unfold energy
  change (∑ i ∈ range M, e i) ≤ δ at ha
  linarith

/-- The error after differencing is small even at points where the
centering correction itself has large modulus. -/
theorem Fits.round {u : ℕ → ℂ} (h : Fits M p δ u) (hM : 0 < M)
    (hδ : δ < 1/20) (hp : 0 < p) (hpd : p ≤ δ) (hmp : M*p^2 ≤ δ) :
    ∃ b < M, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(1-z) * (z^b - poly M u z)‖^2 ≤ 20*(1+5*δ-energy M u) := by
  obtain ⟨R,t,hR,ht,ht' ,ha⟩ := h
  let X := fun i ↦ t*(R i - R (i+1))
  let D := fun i ↦ t*p*R i
  let E := fun i ↦ u i - ((X i - D i : ℝ) : ℂ)
  let v := ∑ i ∈ range M, X i^2
  have hx (i) (hi : i < M) : 0 ≤ X i ∧ X i ≤ 1 := by
    have h0 := sub_nonneg.mpr (hR.2.2 i hi)
    exact ⟨mul_nonneg ht h0,(mul_le_of_le_one_left h0 ht').trans
      ((sub_le_self _ (hR.2.1 (i+1)).1).trans (hR.2.1 i).2)⟩
  have hs : (∑ i ∈ range M, X i) ≤ 1 := by
    unfold X
    rw [← mul_sum,sum_range_sub',hR.1]
    exact (mul_le_of_le_one_right ht (by linarith [(hR.2.1 M).1])).trans ht'
  have hd (i) : 0 ≤ D i ∧ D i ≤ p := by
    exact ⟨mul_nonneg (mul_nonneg ht hp.le) (hR.2.1 i).1,
      (mul_le_of_le_one_right (mul_nonneg ht hp.le) (hR.2.1 i).2).trans
        (mul_le_of_le_one_left hp.le ht')⟩
  have he (i) : t * centered p R i = X i - D i := by unfold centered X D; ring
  simp_rw [he] at ha
  have hcost : energy M u ≤ v + 4*δ := energy_cost hδ hp hpd hmp X D hx hd ha
  obtain ⟨b,hb,hb'⟩ := round_mass hM X (fun i hi ↦ (hx i hi).1) hs
  refine ⟨b,hb,?_⟩
  intro z hz
  let P := poly M (fun i ↦ (X i : ℂ)) z
  let Q := poly M (fun i ↦ (D i : ℂ)) z
  have hw : ‖1-z‖ ≤ 2 := by simpa [hz,one_add_one_eq_two] using norm_sub_le (1:ℂ) z
  have hx' : ‖z^b - P‖ ≤ 2*(1-v) := by
    rw [← poly_single hb]
    unfold P
    rw [poly_sub]
    exact (poly_le _ hz).trans hb'
  have hD : ‖(1-z)*Q‖ ≤ 2*δ :=
    (poly_monotone D (fun i ↦ (hd i).1)
      (fun i hi ↦ mul_le_mul_of_nonneg_left (hR.2.2 i hi) (mul_nonneg ht hp.le)) hz).trans
        (by linarith [(hd 0).2])
  have hE : ‖poly M E z‖ ≤ δ := (poly_le _ hz).trans ha
  have hu : poly M u z = (P-Q)+poly M E z := by
    unfold P Q E
    rw [poly_sub]
    simp only [poly,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  have hh : ‖(1-z) * (z^b - poly M u z)‖ ≤ 4*(1-v)+4*δ := by
    have heq : (1-z) * (z^b - poly M u z) =
        ((1-z)*(z^b-P) + (1-z)*Q) - (1-z)*poly M E z := by rw [hu]; ring
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul (1-z) (z^b-P),norm_mul (1-z) (poly M E z)]
    nlinarith [mul_le_mul hw hx' (norm_nonneg _) (by norm_num),
      mul_le_mul hw hE (norm_nonneg _) (by norm_num)]
  have hv : 0 ≤ v := sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hle : ‖(1-z) * (z^b - poly M u z)‖ ≤ 5 := by linarith
  nlinarith only [hh,hcost,mul_le_mul_of_nonneg_right hle
    (norm_nonneg ((1-z) * (z^b - poly M u z)))]

end RankOne
