module

public import Sharp.Moduli
public import Sharp.Factor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact residues and the quadratic CRT approximation -/

@[expose] public section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

open scoped Real
def coord (q : ℕ) := ((q:ℝ)-1)/(2*q)
def weight (q : ℕ) := 1/(1+Real.cos (π/q))

theorem weight_limit : Tendsto weight atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun q : ℕ => π/(q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e : Tendsto (fun q : ℕ => 1 + Real.cos (π/q)) atTop (𝓝 (2:ℝ)) := by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1:ℝ))).add
      ((continuous_cos.tendsto _).comp h)
  exact tendsto_const_nhds.div e (by norm_num)

theorem weight_pos {q : ℕ} (hq : 2 < q) : 0 < weight q := by
  have hp : (2:ℝ) < q := by exact_mod_cast hq
  have hq' : (0:ℝ) < q := by linarith
  have hn : -(π/2) < 0 := by have := Real.pi_pos; linarith
  have h := Real.cos_pos_of_mem_Ioo (x := π/q) ⟨hn.trans (by positivity),
    div_lt_div_of_pos_left pi_pos (by norm_num) hp⟩
  unfold weight
  positivity

theorem coord_period {q : ℕ} (hq : Odd q) {r s : ℤ} (h : r ≡ s [ZMOD q]) :
    Real.cos (2 * π * r * coord q) = Real.cos (2 * π * s * coord q) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨m,em⟩ := hq
  have he : (r:ℝ) = s + q * (k:ℝ) := by exact_mod_cast (show r = s + q*k by omega)
  have e : (q:ℝ)=2*m+1 := by exact_mod_cast em
  have hp : (0:ℝ) < q := by rw [e]; positivity
  rw [show 2 * π * r * coord q = 2 * π * s * coord q + ((m:ℤ)*k:ℤ) * (2*π) by
    rw [he,coord]
    push_cast
    field_simp
    rw [e]
    ring]
  exact Real.cos_add_int_mul_two_pi _ _


theorem coord_value {q : ℕ} (hq : Odd q) (hp : 2 < q) {r : ℤ} (hr : smallRes q r) :
    (charT r (coord q : Torus)).re =
      if r ≡ 0 [ZMOD q] then 1 else -Real.cos (π/q) := by
  rw [charT_real]
  have h1 : Real.cos (2*π* (1:ℤ) * coord q) = -Real.cos (π/q) := by
    have : 0 < q := by omega
    rw [← Real.cos_pi_sub]
    congr 1
    unfold coord
    push_cast
    field_simp
  split
  next hz => rw [coord_period hq hz]; simp
  next hz =>
    rcases hr.resolve_left hz with h|h
    · exact (coord_period hq h).trans h1
    · rw [coord_period hq h]
      simpa using h1

namespace Moduli

variable {n : ℕ} (m : Moduli n)

theorem odd (i : Fin n) : Odd (m.q i) :=
  (m.prime i).odd_of_ne_two (m.big i).ne'

theorem coord_formula (x y : Cube n) (i : Fin n) :
    Real.cos (2*π*m.diff x y*coord (m.q i)) =
      if x i = y i then 1 else -Real.cos (π / m.q i) := by
  rw [← charT_real,coord_value (m.odd i) (m.big i) (m.diff_res x y i)]
  simp only [m.diff_zero]

/-- Remark B.2. Exact support and the error for every ordered pair, for every prime. -/
theorem coord_error (x y : Cube n) (i : Fin n) :
    |Real.cos (2*π*m.diff x y*coord (m.q i)) -
      (-1:ℝ)^((x i).val + (y i).val)| ≤ π^2/(2*(m.q i:ℝ)^2) := by
  have h : (-1:ℝ)^((x i).val + (y i).val) = if x i = y i then 1 else -1 := by
    rcases cases_bit (x i) with h|h <;> rcases cases_bit (y i) with e|e <;> norm_num [h,e, show (1:Bit).val = 1 by decide]
  rw [m.coord_formula,h]
  split
  · rw [sub_self,abs_zero]; positivity
  · rw [abs_of_nonneg (by linarith [Real.cos_le_one (π/m.q i)])]
    have e := Real.one_sub_sq_div_two_le_cos (x := π/m.q i)
    rw [div_pow] at e
    rw [mul_comm (2:ℝ),← div_div]
    linarith

theorem weight_value {r : ℤ} (i : Fin n) (hr : smallRes (m.q i) r) :
    weight (m.q i) * (charT r (coord (m.q i) : Torus)).re =
      weight (m.q i) - (if ¬ r ≡ 0 [ZMOD m.q i] then 1 else 0) := by
  rw [coord_value (m.odd i) (m.big i) hr]
  by_cases hz : r ≡ 0 [ZMOD m.q i]
  · simp [hz]
  · have hp := weight_pos (m.big i)
    have hn : 1 + Real.cos (π/m.q i) ≠ 0 := by
      intro h
      simp [weight,h] at hp
    simp only [hz,not_false_eq_true,ite_true,ite_false,weight]
    field_simp
    ring

end Moduli

end Sharp
