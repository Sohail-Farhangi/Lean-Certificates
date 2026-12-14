module

public import NilBohr.QuantitativeBohrShell
public import NilBohr.QuantitativeBohrPigeonhole
public import NilBohr.BohrNumericalBound

/-!
# The explicit quantitative Bohr coloring bound

This is the complete shell-coloring argument of Section 2, with a certified
absolute constant. An arithmetic progression indexed by `0 ≤ j ≤ k` has
`k+1` terms; the bound below controls that number, not merely the number of
gaps. The substantive approximation range is `0 < ε ≤ 1/2`.
-/

@[expose] public section
noncomputable section

namespace NilBohr.QuantitativeBohr

/-- Explicit factorial form of the two-color Bohr obstruction. -/
theorem explicit_bohr_shell_blocking (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤
        6 * d * (((4096 * d ^ 2) ^ d).factorial : ℝ) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) ≤ ε := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let M : ℕ := 4096 * d ^ 2
  let L : ℕ := (M ^ d).factorial
  let H : ℕ := Nat.ceil (4 * (d : ℝ) / ε)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := Nat.factorial_pos _
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hH : 0 < H := by
    apply Nat.one_le_ceil_iff.mpr
    positivity
  have hHlo : 4 * (d : ℝ) ≤ (H : ℝ) * ε := by
    have h := Nat.le_ceil (4 * (d : ℝ) / ε)
    exact (div_le_iff₀ hε).mp h
  have hHhi : (H : ℝ) * ε ≤ 4 * d + ε := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 * (d : ℝ) / ε by positivity)
    have hm := mul_le_mul_of_nonneg_right h.le hε.le
    have heq : (4 * (d : ℝ) / ε + 1) * ε = 4 * d + ε := by
      field_simp
    exact hm.trans_eq heq
  refine ⟨L * H, Nat.mul_pos hL hH, ?_, ?_⟩
  · apply (le_div_iff₀ hε).mpr
    have he1 : ε ≤ 1 := by linarith
    have hLd : (L : ℝ) ≤ (d : ℝ) * L := by nlinarith
    have hsmall : (L : ℝ) * ε + ε ≤ 2 * (d : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_left he1 hLR.le
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hHhi hLR.le
    change (((L * H + 1 : ℕ) : ℝ) * ε) ≤ 6 * d * (L : ℝ)
    push_cast
    nlinarith
  · intro α
    let c : ℕ → Fin 2 := fun n => shellColor (fun i => α i * (n : ℝ) / L)
    refine ⟨c, ?_⟩
    intro a y hmono i
    let β : Fin d → ℝ := fun i => α i * (y : ℝ) / L
    let x : Fin d → ℝ := fun i => α i * (a : ℝ) / L
    obtain ⟨q, hq, hqM, z, hz⟩ :=
      bounded_step_simultaneous_approximation_le d M hM β
    have hqL : q ∣ L := Nat.dvd_factorial hq hqM
    obtain ⟨u, hu⟩ := hqL
    have huR : (L : ℝ) = (q : ℝ) * u := by exact_mod_cast hu
    let v : Fin d → ℝ := fun i => (q : ℝ) * β i - z i
    let J : ℕ := u * H
    have hqJ : q * J = L * H := by dsimp [J]; rw [hu]; ring
    have hsmall : speed v ≤ 1 / (4096 * (d : ℝ)) := by
      calc
        speed v ≤ ∑ _i : Fin d, 1 / (M : ℝ) := Finset.sum_le_sum fun i _ => hz i
        _ = (d : ℝ) / M := by simp [div_eq_mul_inv]
        _ = 1 / (4096 * (d : ℝ)) := by
          simp only [M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          field_simp
    have hsubmono : ∀ j : ℕ, j ≤ J →
        shellColor (fun i => x i + (j : ℝ) * v i) = shellColor x := by
      intro j hj
      have hjk : q * j ≤ L * H := by
        rw [← hqJ]
        exact Nat.mul_le_mul_left q hj
      have hm := hmono (q * j) hjk
      have hfun : (fun i => α i * ((a + (q * j) * y : ℕ) : ℝ) / (L : ℝ)) =
          (fun i => (x i + (j : ℝ) * v i) + (((j : ℤ) * z i : ℤ) : ℝ)) := by
        funext i
        dsimp [x, v, β]
        push_cast
        ring
      change shellColor (fun i => α i * ((a + (q * j) * y : ℕ) : ℝ) / (L : ℝ)) =
        shellColor x at hm
      rw [hfun, shellColor_add_int] at hm
      exact hm
    have hshort := monochromatic_line_short hd x v J hsmall hsubmono
    by_contra! hbad
    have hcoord : α i * (y : ℝ) =
        (u : ℝ) * v i + (((u : ℤ) * z i : ℤ) : ℝ) := by
      dsimp [v, β]
      push_cast
      calc
        α i * (y : ℝ) = (L : ℝ) * (α i * (y : ℝ) / (L : ℝ)) := by
          field_simp
        _ = _ := by rw [huR]; ring
    have hdist : integerDistance (α i * (y : ℝ)) ≤ (u : ℝ) * speed v := by
      rw [hcoord, integerDistance_add_int]
      calc
        integerDistance ((u : ℝ) * v i) ≤ |(u : ℝ) * v i| := integerDistance_le_abs _
        _ = (u : ℝ) * |v i| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
        _ ≤ (u : ℝ) * speed v :=
          mul_le_mul_of_nonneg_left (abs_le_speed v i) (Nat.cast_nonneg u)
    have hlarge : 4 * (d : ℝ) ≤ (J : ℝ) * speed v := by
      have hm := mul_le_mul_of_nonneg_left (hbad.le.trans hdist) (Nat.cast_nonneg H)
      have heq : (H : ℝ) * ((u : ℝ) * speed v) = (J : ℝ) * speed v := by
        dsimp [J]
        push_cast
        ring
      rw [heq] at hm
      exact hHlo.trans (by nlinarith)
    linarith

/-- Section 2's stated exponential shape, with the explicit absolute
constant `134217728`. The bound controls the number of terms. -/
theorem exponential_bohr_shell_blocking (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) ≤ ε := by
  obtain ⟨k, hk, hbound, hcolor⟩ := explicit_bohr_shell_blocking d hd ε hε hεhalf
  exact ⟨k, hk, hbound.trans
    (BohrNumericalBound.factorial_exponential_bound_div d hd ε hε), hcolor⟩

/-- A fixed doubling of the absolute constant absorbs halving the target
radius, while retaining the exact dimensional shape. -/
theorem doubled_exponential_bound (d : ℕ) (hd : 0 < d) :
    2 * Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) ≤
      Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let A : ℝ := (134217728 * (d : ℝ) ^ 2) ^ d
  have hbase : (1 : ℝ) ≤ 134217728 * (d : ℝ) ^ 2 := by nlinarith
  have hA1 : 1 ≤ A := one_le_pow₀ hbase
  have hexp : 2 ≤ Real.exp A := by
    have h := Real.add_one_le_exp A
    linarith
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ d := le_self_pow₀ (by norm_num) (by omega)
  have hdouble : 2 * A ≤ (268435456 * (d : ℝ) ^ 2) ^ d := by
    calc
      2 * A ≤ (2 : ℝ) ^ d * A := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (268435456 * (d : ℝ) ^ 2) ^ d := by
        dsimp [A]
        rw [← mul_pow]
        congr 1
        ring
  calc
    2 * Real.exp A ≤ Real.exp A * Real.exp A :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos A).le
    _ = Real.exp (A + A) := (Real.exp_add A A).symm
    _ ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) :=
      Real.exp_le_exp.mpr (by linarith)

/-- The open-neighborhood form of Section 2. The length is uniform before
the frequency vector is supplied, and every monochromatic progression has
its difference in the open Bohr neighborhood of radius `ε`. -/
theorem exponential_bohr_shell_blocking_open (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) < ε := by
  obtain ⟨k, hk, hb, hc⟩ := exponential_bohr_shell_blocking d hd (ε / 2)
    (by positivity) (by linarith)
  refine ⟨k, hk, hb.trans ?_, ?_⟩
  · calc
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / (ε / 2) =
          (2 * Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d)) / ε := by ring
      _ ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε :=
        div_le_div_of_nonneg_right (doubled_exponential_bound d hd) hε.le
  · intro α
    obtain ⟨c, hc⟩ := hc α
    refine ⟨c, ?_⟩
    intro a y hmono i
    have hi := hc a y hmono i
    linarith

/-- An endpoint-safe formulation for every positive radius. The harmless
`max 2` records the minimum permitted progression length when `ε` is large. -/
theorem exponential_bohr_shell_blocking_all_radii (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤
        max 2 (Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε) ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) < ε := by
  by_cases hsmall : ε ≤ 1 / 2
  · obtain ⟨k, hk, hb, hc⟩ := exponential_bohr_shell_blocking_open d hd ε hε hsmall
    exact ⟨k, hk, hb.trans (le_max_right _ _), hc⟩
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · norm_num only [Nat.cast_add, Nat.cast_one]
      exact le_max_left _ _
    · intro α
      refine ⟨fun _ => 0, ?_⟩
      intro a y hmono i
      exact (integerDistance_le_half _).trans_lt (lt_of_not_ge hsmall)

end NilBohr.QuantitativeBohr
