module

public import NilBohr.QuantitativeBohrEnergy

/-!
# An explicit two-color torus shell obstruction

With shell parameter `1024*d`, a monochromatic sequence with coordinate
speed at most `1/(4096*d)` cannot travel for time `2*d/speed`.
-/

@[expose] public section
noncomputable section

namespace NilBohr.QuantitativeBohr

def shellColor {d : ℕ} (x : Fin d → ℝ) : Fin 2 :=
  ⟨(Int.floor (1024 * (d : ℝ) * energy x) % (2 : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero (by decide : 2 ≠ 0)).mpr
      (Int.emod_lt_of_pos _ (by norm_num))⟩

theorem shellColor_cast {d : ℕ} (x : Fin d → ℝ) :
    ((shellColor x).val : ℤ) = Int.floor (1024 * (d : ℝ) * energy x) % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem shellColor_add_int {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) :
    shellColor (fun i => x i + z i) = shellColor x := by
  simp only [shellColor, energy_add_int]

theorem floor_eq_of_close_same_parity (x y : ℝ) (hclose : |x - y| ≤ 1 / 4)
    (hparity : Int.floor x % 2 = Int.floor y % 2) : Int.floor x = Int.floor y := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hy0 := Int.floor_le y
  have hy1 := Int.lt_floor_add_one y
  have hxy := abs_le.mp hclose
  have hloR : (-2 : ℝ) < (Int.floor x : ℝ) - Int.floor y := by linarith
  have hhiR : (Int.floor x : ℝ) - Int.floor y < 2 := by linarith
  have hlo : (-2 : ℤ) < Int.floor x - Int.floor y := by exact_mod_cast hloR
  have hhi : Int.floor x - Int.floor y < 2 := by exact_mod_cast hhiR
  omega

theorem abs_sub_lt_one_of_floor_eq (x y : ℝ) (h : Int.floor x = Int.floor y) :
    |x - y| < 1 := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hy0 := Int.floor_le y
  have hy1 := Int.lt_floor_add_one y
  rw [h] at hx0 hx1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Quantitative shell confinement. A sufficiently fine monochromatic
integer sample cannot span the explicit geometric escape time. -/
theorem monochromatic_line_short {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (J : ℕ)
    (hsmall : speed v ≤ 1 / (4096 * d))
    (hmono : ∀ j : ℕ, j ≤ J →
      shellColor (fun i => x i + (j : ℝ) * v i) = shellColor x) :
    (J : ℝ) * speed v < 2 * d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let K : ℝ := 1024 * d
  have hK : 0 < K := by dsimp [K]; positivity
  have hKS : K * speed v ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hsmall hK.le
    have heq : K * (1 / (4096 * d)) = (1 / 4 : ℝ) := by
      dsimp [K]
      field_simp
      ring
    rwa [heq] at hm
  have hstep : ∀ j : ℕ, j < J →
      Int.floor (K * curveEnergy x v (j + 1 : ℕ)) =
        Int.floor (K * curveEnergy x v j) := by
    intro j hj
    apply floor_eq_of_close_same_parity
    · have hL := curveEnergy_lipschitz x v (j : ℝ) ((j + 1 : ℕ) : ℝ)
      have hL' : |curveEnergy x v (j + 1 : ℕ) - curveEnergy x v j| ≤ speed v := by
        simpa using hL
      rw [← mul_sub, abs_mul, abs_of_nonneg hK.le]
      exact (mul_le_mul_of_nonneg_left hL' hK.le).trans hKS
    · have heq := (hmono (j + 1) (by omega)).trans (hmono j (by omega)).symm
      have hc := congrArg (fun c : Fin 2 => (c.val : ℤ)) heq
      simpa only [shellColor_cast, K, curveEnergy] using hc
  have hfloor : ∀ j : ℕ, j ≤ J →
      Int.floor (K * curveEnergy x v j) = Int.floor (K * curveEnergy x v 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      exact (hstep j (by omega)).trans (ih (by omega))
  have hsamples : ∀ j : ℕ, j ≤ J →
      |curveEnergy x v j - curveEnergy x v 0| ≤ 1 / K := by
    intro j hj
    have hb := abs_sub_lt_one_of_floor_eq (K * curveEnergy x v j)
      (K * curveEnergy x v 0) (hfloor j hj)
    rw [← mul_sub, abs_mul, abs_of_nonneg hK.le] at hb
    apply (le_div_iff₀ hK).mpr
    nlinarith
  by_contra! hlength
  have hv : 0 < speed v := by
    have hnonneg := speed_nonneg v
    by_contra! hnonpos
    have hz : speed v = 0 := le_antisymm hnonpos hnonneg
    rw [hz, mul_zero] at hlength
    linarith
  have hT : 2 * d / speed v ≤ (J : ℝ) := (div_le_iff₀ hv).mpr (by nlinarith)
  apply not_confined_curveEnergy hd x v hv (curveEnergy x v 0)
  intro t ht
  let j := Nat.floor t
  have hj : j ≤ J := Nat.floor_le_of_le (ht.2.trans hT)
  have hjt : (j : ℝ) ≤ t := Nat.floor_le ht.1
  have htj : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
  have hdist : |t - (j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hL : |curveEnergy x v t - curveEnergy x v j| ≤ speed v :=
    (curveEnergy_lipschitz x v j t).trans
      (by nlinarith [speed_nonneg v])
  have hsample := hsamples j hj
  have htriangle : |curveEnergy x v t - curveEnergy x v 0| ≤ speed v + 1 / K := by
    calc
      |curveEnergy x v t - curveEnergy x v 0| =
          |(curveEnergy x v t - curveEnergy x v j) +
            (curveEnergy x v j - curveEnergy x v 0)| := by congr 1; ring
      _ ≤ |curveEnergy x v t - curveEnergy x v j| +
          |curveEnergy x v j - curveEnergy x v 0| := abs_add_le _ _
      _ ≤ speed v + 1 / K := add_le_add hL hsample
  have hnumeric : 1 / (4096 * (d : ℝ)) + 1 / K ≤ 1 / (256 * d) := by
    have heq : 1 / (256 * (d : ℝ)) - (1 / (4096 * d) + 1 / K) =
        (11 / 4096 : ℝ) / d := by dsimp [K]; ring
    have hn : (0 : ℝ) ≤ (11 / 4096 : ℝ) / d := by positivity
    linarith
  exact htriangle.trans ((add_le_add hsmall le_rfl).trans hnumeric)

end NilBohr.QuantitativeBohr
