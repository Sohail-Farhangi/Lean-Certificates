module

public import PMix.Rounding
public import PMix.SuperLog

/-! # Deep runs: transferring the scalar lacunary estimate (§6.3)

The approximating frequency, the approximated scalar sequence, and the
window start may all vary with the length. We use the same positive
fraction of each window and lose at most a factor two in the threshold.
-/

@[expose] public section
noncomputable section

open Finset

namespace PMix.Rounding

/-- Sites where the given scalar is separated from the integer lattice. -/
def separatedIndices (f : ℕ → ℝ) (η : ℝ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun j => η < error (f j)

/-- Uniformity in the annulus, in the quantifiers of §3. -/
def ScalarSuperLog (l a b η : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ N : ℕ, ∀ n ≥ N, ∀ u : ℝ, a ≤ |u| → |u| ≤ b →
    K * Real.log n ≤ (badIndices l u η n).card

variable {l a b η ω u : ℝ} {m r : ℕ}

theorem error_change (x y : ℝ) : error x ≤ |x-y| + error y :=
  (error_le x (round y)).trans (abs_sub_le x y ↑(round y))

theorem error_transfer {x y : ℝ} (hx : η < error x) (hy : |y-x| ≤ η/2) :
    η/2 < error y := by
  rw [abs_sub_comm] at hy
  linarith only [hx,hy,error_change x y]

/-- No approximation is required outside the initial prefix. -/
theorem badIndices_subset {f : ℕ → ℝ} (hr : r ≤ m)
    (h : ∀ j < r, |f j - u*l^j| ≤ η/2) :
    badIndices l u η r ⊆ separatedIndices f (η/2) m := by
  intro j hj
  obtain ⟨hj,hδ⟩ := mem_filter.mp hj
  have hjr := mem_range.mp hj
  exact mem_filter.mpr ⟨mem_range.mpr (hjr.trans_le hr), error_transfer hδ (h j hjr)⟩

/-- Even if the approximation length exceeds the window, we need only the
first `m` terms. Both the original logarithm and any lower length cutoff
can be absorbed uniformly in the truncation. -/
theorem comparable_prefix (hω : 0 < ω) (K : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∃ r : ℕ, K ≤ r ∧ r ≤ m ∧ r ≤ ⌊ω*m⌋₊ ∧
      Real.log (m : ℝ) ≤ 2 * Real.log (r : ℝ) := by
  let q := min 1 (ω/2)
  have hq : 0 < q := lt_min zero_lt_one (half_pos hω)
  obtain ⟨L,hL⟩ := Schedule.log_transfer hq
  obtain ⟨N,hN⟩ := exists_nat_gt (((K : ℝ)+1) / q)
  refine ⟨L+N, fun m hm => ?_⟩
  have hbase : (K : ℝ)+1 ≤ q * m := by
    rw [mul_comm, ← div_le_iff₀ hq]
    exact hN.le.trans (Nat.cast_le.mpr (by omega))
  have hlarge : q * m ≤ (↑(min m ⌊ω*m⌋₊) : ℝ) := by
    rw [Nat.cast_min]
    refine le_min (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_left _ _)) ?_
    have hscale := mul_le_mul_of_nonneg_right (show q ≤ ω/2 from min_le_right _ _) (Nat.cast_nonneg m)
    have hr := Nat.lt_floor_add_one (ω * m)
    linarith only [hbase, hscale, hr, Nat.cast_nonneg (α := ℝ) K]
  refine ⟨min m ⌊ω*m⌋₊, ?_, min_le_left _ _, min_le_right _ _, hL m (by omega) _ hlarge⟩
  exact Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_right zero_le_one).trans (hbase.trans hlarge))

/-- The deep-run transfer. A single cutoff works for all admissible
frequencies and all approximants, with no consistency assumption across
different window lengths. -/
theorem ScalarSuperLog.deep_run (hs : ScalarSuperLog l a b η) (hω : 0 < ω) :
    ∀ K : ℝ, 0 < K → ∃ N : ℕ, ∀ m ≥ N, ∀ u : ℝ, a ≤ |u| → |u| ≤ b →
      ∀ f : ℕ → ℝ, (∀ j < ⌊ω*m⌋₊, |f j - u*l^j| ≤ η/2) →
        K * Real.log m ≤ (separatedIndices f (η/2) m).card := by
  intro K hK
  obtain ⟨L,hL⟩ := hs (2*K) (by positivity)
  obtain ⟨N,hN⟩ := comparable_prefix hω L
  refine ⟨N, fun m hm v hmin hmax f hf => ?_⟩
  obtain ⟨r,hr,hrm,hrω,hlog⟩ := hN m hm
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (badIndices_subset
    (l := l) (u := v) hrm (fun j hj => hf j (hj.trans_le hrω)))))
  refine le_trans ?_ (hL r hr v hmin hmax)
  linarith only [mul_le_mul_of_nonneg_left hlog hK.le]

/-- The uniform exponential error in the Perron approximation can be
absorbed by a cutoff independent of the frequency. -/
theorem deep_error_cutoff {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, C * Real.exp (-(γ * m)) ≤ η / 2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log (C / (η / 2)) / γ)
  refine ⟨N, fun m hm => ?_⟩
  have hlog : Real.log (C / (η / 2)) ≤ γ * m := by
    rw [mul_comm, ← div_le_iff₀ hγ]
    exact hN.le.trans (Nat.cast_le.mpr hm)
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hC (half_pos hη))] at he
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (η / 2)]
  exact (div_le_iff₀ (half_pos hη)).mp he

/-- Form directly usable as the deep-run input to
`Schedule.Sparse.superLog`. The scalar approximant may be chosen anew for
each window; for example, it may be one coordinate of the row test. -/
theorem ScalarSuperLog.deep_test (hs : ScalarSuperLog l a b η) (hω : 0 < ω)
    (hη : 0 < η) {C γ ζ₀ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    {D : ℕ → ℕ} {R : Set (ℕ × ℕ)} {I : Type*}
    (startAt : I → ℕ) (cnt : I → ℕ → ℕ)
    (approx : ∀ m : ℕ, ∀ i, ∀ h : ℕ,
      ζ₀*m ≤ (h : ℝ) → h ≤ startAt i →
      (∀ j, startAt i - h ≤ j → j < startAt i + m → Schedule.forced Schedule.dyadic D R j) →
      ∃ (v : ℝ) (f : ℕ → ℝ), a ≤ |v| ∧ |v| ≤ b ∧
        (∀ j < ⌊ω*m⌋₊, |f j - v*l^j| ≤ C * Real.exp (-(γ*m))) ∧
        (separatedIndices f (η/2) m).card ≤ cnt i m) :
    ∀ K : ℝ, 0 < K → ∃ L : ℕ, ∀ m ≥ L, ∀ i, ∀ h : ℕ,
      ζ₀*m ≤ (h : ℝ) → h ≤ startAt i →
      (∀ j, startAt i - h ≤ j → j < startAt i + m → Schedule.forced Schedule.dyadic D R j) →
      K * Real.log m ≤ cnt i m := by
  intro K hK
  obtain ⟨N,hN⟩ := hs.deep_run hω K hK
  obtain ⟨L,hL⟩ := deep_error_cutoff hC hγ hη
  refine ⟨N+L, fun m hm i h hdeep hpast hrun => ?_⟩
  obtain ⟨v,f,ha,hb,hf,hcnt⟩ := approx m i h hdeep hpast hrun
  exact (hN m (by omega) v ha hb f fun j hj =>
    (hf j hj).trans (hL m (by omega))).trans (Nat.cast_le.mpr hcnt)

end PMix.Rounding
