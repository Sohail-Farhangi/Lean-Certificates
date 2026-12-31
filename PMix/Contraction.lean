module

public import PMix.SectionMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Projective contraction along induction words (§4.4)

Use the relative width of a multiplicative sandwich instead of its log.
It contracts geometrically even before restricting to bounded diameters.
-/
@[expose] public section
noncomputable section

open Set Matrix Finset
open scoped Matrix ENNReal
namespace PMix.SectionMap
variable {k : ℕ} {x y : Fin k → ℝ} {r c : ℝ} {A : Matrix (Fin k) (Fin k) ℝ}

def Close (x y : Fin k → ℝ) (r : ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ (∀ i, m * y i ≤ x i) ∧ ∀ i, x i ≤ ((1+r)*m) * y i

theorem Close.sides (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    {m M : ℝ} (h₁ : ∀ i, m * y i ≤ x i) (h₂ : ∀ i, x i ≤ M * y i) :
    m ≤ 1 ∧ 1 ≤ M := by
  constructor
  · simpa only [← mul_sum, hy.2, hx.2, mul_one] using sum_le_sum (s := univ) (fun i _ ↦ h₁ i)
  · simpa only [← mul_sum, hy.2, hx.2, mul_one] using sum_le_sum (s := univ) (fun i _ ↦ h₂ i)


theorem simplex_le (hy : y ∈ simplex k) (i : Fin k) : y i ≤ 1 :=
  (single_le_sum (f := y) (fun j _ ↦ hy.1 j) (mem_univ i)).trans_eq hy.2

theorem Close.dist (h : Close x y r) (hr : 0 ≤ r)
    (hx : x ∈ simplex k) (hy : y ∈ simplex k) : dist x y ≤ r := by
  obtain ⟨m,hm,h₁,h₂⟩ := h
  obtain ⟨hm₁,hm₂⟩ := Close.sides hx hy h₁ h₂
  have hu : (1+r)*m ≤ 1+r := mul_le_of_le_one_right (by linarith) hm₁
  have hl : 1-r ≤ m := by nlinarith
  refine (dist_pi_le_iff hr).2 fun i ↦ ?_
  rw [Real.dist_eq,abs_le]
  have he := mul_le_of_le_one_right hr (simplex_le hy i)
  constructor
  · linarith [(mul_le_mul_of_nonneg_right hl (hy.1 i)).trans (h₁ i)]
  · linarith [(h₂ i).trans (mul_le_mul_of_nonneg_right hu (hy.1 i))]


def Overlap (A : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) (c : ℝ) : Prop :=
  ∀ i j, c * (A *ᵥ y) i ≤ A i j

theorem overlap_of_row (hy : y ∈ simplex k)
    (ha : ∀ i j t, c * A i t ≤ A i j) : Overlap A y c := by
  intro i j
  simp only [mulVec,dotProduct,mul_sum,← mul_assoc]
  calc
    _ ≤ ∑ t, A i j * y t := sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_right (ha i j t) (hy.1 t)
    _ = _ := by rw [← mul_sum, hy.2, mul_one]

theorem row_gap (ha : Overlap A y c) (hy : y ∈ simplex k) (hx : x ∈ simplex k)
    {m : ℝ} (hlo : ∀ j, m * y j ≤ x j) (i : Fin k) :
    (m + c * (1-m)) * (A *ᵥ y) i ≤ (A *ᵥ x) i := by
  have h := sum_le_sum (s := univ) (fun j _ ↦
    mul_le_mul_of_nonneg_right (ha i j) (sub_nonneg.mpr (hlo j)))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hy.2, hx.2, mul_one] at h
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (A i _) m, ← mul_sum] at h
  unfold mulVec dotProduct at *
  linarith

theorem row_upper (ha : Overlap A y c) (hy : y ∈ simplex k) (hx : x ∈ simplex k)
    {m : ℝ} (hup : ∀ j, x j ≤ m * y j) (i : Fin k) :
    (A *ᵥ x) i ≤ (m + c * (1-m)) * (A *ᵥ y) i := by
  have h := sum_le_sum (s := univ) (fun j _ ↦
    mul_le_mul_of_nonneg_right (ha i j) (sub_nonneg.mpr (hup j)))
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hy.2, hx.2, mul_one] at h
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (A i _) m, ← mul_sum] at h
  unfold mulVec dotProduct at *
  linarith


theorem Close.project (h : Close x y r) (hr : 0 ≤ r) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    (hA : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, 0 < ∑ i, A i j)
    (ha : Overlap A y c) :
    Close (SectionMap.project A x) (SectionMap.project A y) ((1-c)*r) := by
  obtain ⟨m,hm,h₁,h₂⟩ := h
  obtain ⟨hm₁,_⟩ := Close.sides hx hy h₁ h₂
  have hxm := mass_pos hcol hx
  have hym := mass_pos hcol hy
  let z := m + c * (1-m)
  have hmz : m ≤ z := le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hm₁))
  have hzp := hm.trans_le hmz
  refine ⟨z * mass A y / mass A x, by positivity, ?_, ?_⟩
  · intro i
    simp only [SectionMap.project, Pi.smul_apply, smul_eq_mul]
    field_simp
    exact row_gap ha hy hx h₁ i
  · intro i
    have hyi : 0 ≤ (A *ᵥ y) i := by
      unfold mulVec dotProduct
      exact sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hy.1 j)
    have hm' : (1+r)*m + c*(1-(1+r)*m) ≤ (1+(1-c)*r)*z := by
      have hmul := mul_le_mul_of_nonneg_left hmz (mul_nonneg (sub_nonneg.mpr hc₁) hr)
      unfold z at *
      linarith
    simp only [SectionMap.project, Pi.smul_apply, smul_eq_mul]
    field_simp
    exact (row_upper ha hy hx h₂ i).trans (mul_le_mul_of_nonneg_right hm' hyi)

theorem close_of_floor (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    (hc : 0 < c) (hcx : ∀ i, c ≤ x i) (hcy : ∀ i, c ≤ y i) :
    Close x y (c⁻¹ * c⁻¹) := by
  refine ⟨c,hc,fun i ↦ (mul_le_of_le_one_right hc.le (simplex_le hy i)).trans (hcx i),?_⟩
  intro i
  have hu : 1 ≤ (1 + c⁻¹ * c⁻¹) * c * c := by
    field_simp
    nlinarith
  exact (simplex_le hx i).trans (hu.trans (mul_le_mul_of_nonneg_left (hcy i) (by positivity)))

end PMix.SectionMap
