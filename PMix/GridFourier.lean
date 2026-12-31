module

public import PMix.GridBound
public import Mathlib.Algebra.Ring.GeomSum

/-! # Finite Fourier orthogonality for a separated integer grid -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PMix.Tower.Grid

theorem phase_ne_one {t : ℝ} (hn : t ≠ 0) (ht : |t| < 1) : phase t ≠ 1 := by
  intro he
  have h := phase_gap t 0
  rw [sub_zero, he,phase_zero, sub_self,norm_zero,Rounding.error] at h
  have h₁ : t - round t = 0 := abs_nonpos_iff.mp (by linarith only [h])
  have he' := sub_eq_zero.mp h₁
  have hh : |(round t : ℤ)| < 1 := by
    exact_mod_cast (show |((round t : ℤ) : ℝ)| < 1 by rwa [← he'])
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hh
  have hz : round t = 0 := by omega
  exact hn (by simpa [hz] using he')

theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  have hn : phase t ≠ 0 := by simp [Tower.phase]
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase,← phase_add,add_neg_cancel,phase_zero]
  norm_num

variable {N : ℕ} {s t : Finset ℕ} {v : ℕ → ℤ}

def fourier (N : ℕ) (v : ℕ → ℤ) (i j : ℕ) := phase ((i : ℝ) * (v j / (N : ℝ)))

theorem column_orthogonal (hN : 0 < N) {j l : ℕ} (hne : v j ≠ v l)
    (hd : |((v j : ℝ) - v l)| < N) :
    ∑ i ∈ range N, fourier N v i j * conj (fourier N v i l) = 0 := by
  let t := ((v j : ℝ) - v l) / N
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have ht : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)) hN'.ne'
  have ha : |t| < 1 := by
    unfold t
    rw [abs_div, abs_of_pos hN']
    exact (div_lt_one hN').mpr hd
  have hs : phase t ^ N = 1 := by
    rw [phase_pow,show (N:ℝ)*t = ((v j-v l : ℤ) : ℝ) by
      unfold t
      rw [Int.cast_sub,mul_div_cancel₀ _ hN'.ne'],phase_int]
  have hz := (mul_eq_zero.mp ((geom_sum_mul (phase t) N).trans
    (sub_eq_zero.mpr hs))).resolve_right (sub_ne_zero.mpr (phase_ne_one ht ha))
  refine Eq.trans (sum_congr rfl (fun i _ ↦ ?_)) hz
  rw [fourier,fourier,phase_conj,← phase_add,phase_pow]
  congr 1
  unfold t
  ring

theorem fourier_orthogonal (hN : 0 < N)
    (hv : ∀ j ∈ t, ∀ l ∈ t, j ≠ l → v j ≠ v l ∧ |((v j : ℝ) - v l)| < N)
    (j : ℕ) (hj : j ∈ t) (l : ℕ) (hl : l ∈ t) :
    ∑ i ∈ range N, fourier N v i j * conj (fourier N v i l) =
      if j = l then (N : ℂ) else 0 := by
  by_cases h : j = l
  · subst l
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,fourier]
  rw [ite_eq_right h]
  exact column_orthogonal hN (hv j hj l hl h).1 (hv j hj l hl h).2

theorem fourier_energy (hN : 0 < N)
    (hv : ∀ j ∈ t, ∀ l ∈ t, j ≠ l → v j ≠ v l ∧ |((v j : ℝ) - v l)| < N)
    (b : ℕ → ℂ) : energy (range N) (image t (fourier N v) b) = N * energy t b := by
  let K := fourier N v
  have he (j : ℕ) (hj : j ∈ t) :
      (∑ i ∈ range N, K i j * conj (image t K b i)) = N * conj (b j) := by
    simp only [image,map_sum,map_mul,mul_sum,← mul_assoc]
    rw [sum_comm]
    have h (l : ℕ) (hl : l ∈ t) :
        (∑ i ∈ range N, K i j * conj (K i l) * conj (b l)) =
          (if j = l then (N:ℂ) else 0) * conj (b l) := by
      rw [← sum_mul]
      exact congrArg (· * conj (b l)) (fourier_orthogonal hN hv j hj l hl)
    rw [sum_congr rfl h]
    simp [ite_mul,hj]
  apply Complex.ofReal_injective
  change ((energy (range N) (image t K b) : ℝ) : ℂ) = _
  rw [energy,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    energy,Complex.ofReal_sum,mul_sum]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have hm (i : ℕ) : image t K b i * conj (image t K b i) =
      ∑ j ∈ t, b j * (K i j * conj (image t K b i)) := by
    rw [show image t K b i = ∑ j ∈ t, K i j * b j from rfl, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  simp_rw [hm]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_sum,he j hj]
  ring

theorem controlled_fourier (hN : 0 < N)
    (hv : ∀ j ∈ t, ∀ l ∈ t, j ≠ l → v j ≠ v l ∧ |((v j : ℝ) - v l)| < N)
    {r : ℕ → ℕ} (hr : Set.InjOn r (↑s)) (hs : ∀ i ∈ s, r i < N) :
    Controlled s t (fun i ↦ fourier N v (r i)) N 1 := by
  apply controlled_of_energy
  intro b
  rw [← fourier_energy hN hv]
  have hsub : s.image r ⊆ range N := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hs i hi)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i ↦ ‖image t (fourier N v) b i‖^2) (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_image hr]
  exact le_rfl

end PMix.Tower.Grid
