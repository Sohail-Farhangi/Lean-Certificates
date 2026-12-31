module

public import PMix.WindowCases
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Superlogarithmic counts and comparable windows (§6.3)
The three estimates are allowed to have unrelated large-length cutoffs.
The count is monotone only in the terminal index for a fixed starting site
and a fixed choice of frequency. Nothing shifts the initial integer clock.
-/
@[expose] public section
noncomputable section
open Finset

namespace PMix.Schedule

variable {I : Type*} {δ c ζ ζ₀ δ₁ : ℝ} {C T : ℕ}
  {D : ℕ → ℕ} {R : Set (ℕ × ℕ)}

def SuperLog (cnt : I → ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ N : ℕ, ∀ n ≥ N, ∀ i, K * Real.log n ≤ cnt i n

theorem log_transfer {q : ℝ} (hq : 0 < q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, q * n ≤ (m : ℝ) →
      Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / q^2)
  refine ⟨N,fun n hn m hm ↦ ?_⟩
  have hlt := hN.trans_le (Nat.cast_le.mpr hn)
  have hpos : 0 < (n : ℝ) := lt_trans (by positivity) hlt
  have hq' := (div_lt_iff₀ (by positivity : 0 < q^2)).mp hlt
  have hsq := mul_le_mul hm hm (mul_pos hq hpos).le ((mul_pos hq hpos).le.trans hm)
  have he : (n : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith only [hsq, mul_lt_mul_of_pos_right hq' hpos]
  simpa [Real.log_pow] using Real.log_le_log hpos he

theorem Sparse.superLog (H : Sparse δ C D R) (P : WindowParameters δ c ζ ζ₀ δ₁ T)
    {cnt : I → ℕ → ℕ} (startAt : I → ℕ) (hmono : ∀ i, Monotone (cnt i))
    (sparse : ∀ K : ℝ, 0 < K → ∃ L : ℕ, ∀ k ≥ L, ∀ i,
      ((sites dyadic D R (startAt i) k).card : ℝ) ≤ c * k → K * Real.log k ≤ cnt i k)
    (deep : ∀ K : ℝ, 0 < K → ∃ L : ℕ, ∀ m ≥ L, ∀ i, ∀ h : ℕ,
      ζ₀ * m ≤ (h : ℝ) → h ≤ startAt i →
      (∀ u, startAt i - h ≤ u → u < startAt i + m → forced dyadic D R u) →
      K * Real.log m ≤ cnt i m)
    (entering : ∀ K : ℝ, 0 < K → ∃ L : ℕ, ∀ m ≥ L, ∀ i, ∀ p : ℕ,
      (p : ℝ) ≤ ζ * m → T*m + 1 ≤ startAt i →
      ((sites dyadic D R (startAt i-T*m) (T*m)).card : ℝ) < δ₁ * m →
      (∀ u, startAt i + p ≤ u → u < startAt i + p + m → forced dyadic D R u) →
      K * Real.log m ≤ cnt i (p+m)) : SuperLog cnt := by
  intro K hK
  have hK' : 0 < 2*K := by positivity
  obtain ⟨L₁,h₁⟩ := sparse _ hK'
  obtain ⟨L₂,h₂⟩ := deep _ hK'
  obtain ⟨L₃,h₃⟩ := entering _ hK'
  have hc := P.c_pos
  have hz := P.zeta_pos
  obtain ⟨L,hL⟩ := P.threshold (L₁+L₂+L₃)
  obtain ⟨J,hJ⟩ := log_transfer (show 0 < c * ζ / 2 by positivity)
  obtain ⟨M,hM⟩ := log_transfer (show 0 < c / 2 by positivity)
  refine ⟨L+J+M+1,fun n hn i ↦ ?_⟩
  have go (m k : ℕ) (hlog : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ)) (hk : k ≤ n)
      (hbound : 2*K * Real.log m ≤ cnt i k) : K * Real.log n ≤ cnt i n := by
    have he : (cnt i k : ℝ) ≤ cnt i n := Nat.cast_le.mpr (hmono i hk)
    linarith only [he, hbound, mul_le_mul_of_nonneg_left hlog hK.le]
  cases H.window_cases P (startAt i) n (by omega) with
  | sparse k hk hlarge ht =>
    have h := hL n (by omega) k (Or.inl hlarge)
    exact go k k (hJ n (by omega) k hlarge) hk (h₁ _ (by omega) i ht)
  | deep j m hm hlarge hdep hpast hrun =>
    have h := hL n (by omega) m (Or.inr hlarge)
    exact go m m (hM n (by omega) m hlarge) hm (h₂ _ (by omega) i j hdep hpast hrun)
  | entering p m hm hlarge hshort hstart hpast hrun =>
    have h := hL n (by omega) m (Or.inr hlarge)
    exact go m (p+m) (hM n (by omega) m hlarge) hm
      (h₃ _ (by omega) i p hshort hstart hpast hrun)

end PMix.Schedule
