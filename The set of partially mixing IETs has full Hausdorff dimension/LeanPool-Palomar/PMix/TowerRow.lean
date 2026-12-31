module

public import PMix.TowerPhase

/-! # Cancellation in a normalized tower row

The row below is an arbitrary finite vector of complex coefficients.
The strict estimate groups two terms *before* applying the triangle
inequality. Their column and weight agree; thus all subsequent factors
on that column are common to the two terms.
-/

@[expose] public section
noncomputable section
open Finset
namespace PMix.Tower

variable {A ι : Type*} [Fintype ι]

def rowSize (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖

theorem rowSize_nonneg (v : ι → ℂ) : 0 ≤ rowSize v :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem rowSize_add (v u : ι → ℂ) :
    rowSize (v+u) ≤ rowSize v + rowSize u := by
  rw [rowSize,rowSize,rowSize,← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ norm_add_le (v i) (u i)

theorem rowSize_mul (z : ℂ) (v : ι → ℂ) :
    rowSize (z • v) = ‖z‖ * rowSize v := by
  simp only [rowSize,Pi.smul_apply,smul_eq_mul,norm_mul,mul_sum]

theorem rowSize_sum {s : Finset ℕ} {v : ℕ → ι → ℂ} {cost : ℕ → ℝ}
    (h : ∀ i ∈ s, rowSize (v i) ≤ cost i) :
    rowSize (∑ i ∈ s, v i) ≤ ∑ i ∈ s, cost i := by
  apply le_trans _ (sum_le_sum h)
  simp only [rowSize,Finset.sum_apply]
  rw [sum_comm (s := s)]
  exact sum_le_sum fun i _ ↦ norm_sum_le _ _

theorem two_term_loss {s : Finset ℕ} {v : ℕ → ι → ℂ} {cost : ℕ → ℝ}
    (h : ∀ i ∈ s, rowSize (v i) ≤ cost i) {j l : ℕ} (hj : j ∈ s) (hl : l ∈ s)
    (hne : l ≠ j) {d : ℝ} (hloss : rowSize (v j + v l) + d ≤ cost j + cost l) :
    rowSize (∑ i ∈ s, v i) + d ≤ ∑ i ∈ s, cost i := by
  have hl' : l ∈ s.erase j := mem_erase.mpr ⟨hne,hl⟩
  have hrest := rowSize_sum (s := (s.erase j).erase l) (v := v) (cost := cost)
    fun i hi ↦ h i (mem_of_mem_erase (mem_of_mem_erase hi))
  rw [← add_sum_erase s v hj,← add_sum_erase _ v hl',← add_assoc,
    ← add_sum_erase s cost hj,← add_sum_erase _ cost hl',← add_assoc]
  linarith only [rowSize_add (v j + v l) (∑ i ∈ (s.erase j).erase l, v i),hrest,hloss]

/-- One stack of towers; v and w are start heights and normalized weights. -/
structure Stack (A : Type*) where
  slots : Finset ℕ
  label : ℕ → A
  v : ℕ → ℝ
  w : ℕ → ℝ
  nonneg : ∀ j ∈ slots, 0 ≤ w j
  total : ∑ j ∈ slots, w j = 1

namespace Stack
variable (W : Stack A) {ω R τ b : ℝ} {F : A → ι → ℂ}

def term (ω : ℝ) (F : A → ι → ℂ) (j : ℕ) :=
  ((W.w j : ℂ) * phase (ω * W.v j)) • F (W.label j)

def push (ω : ℝ) (F : A → ι → ℂ) := ∑ j ∈ W.slots, W.term ω F j

def Separated (ω τ b : ℝ) : Prop :=
  ∃ j ∈ W.slots, ∃ l ∈ W.slots, l ≠ j ∧ W.label l = W.label j ∧ W.w l = W.w j ∧
    b ≤ W.w j ∧ τ ≤ Rounding.error (ω * (W.v j - W.v l))

theorem term_le (ω : ℝ) (hF : ∀ a, rowSize (F a) ≤ R) (j : ℕ) (hj : j ∈ W.slots) :
    rowSize (W.term ω F j) ≤ W.w j * R := by
  rw [term,rowSize_mul,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (W.nonneg j hj)]
  exact mul_le_mul_of_nonneg_left (hF _) (W.nonneg j hj)

theorem push_le (ω : ℝ) (hF : ∀ a, rowSize (F a) ≤ R) :
    rowSize (W.push ω F) ≤ R :=
  (rowSize_sum (W.term_le ω hF)).trans_eq (by rw [← sum_mul,W.total,one_mul])

theorem push_loss (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hF : ∀ a, rowSize (F a) ≤ R)
    (h : W.Separated ω τ b) :
    rowSize (W.push ω F) ≤ (1 - 4*b*τ^2) * R := by
  obtain ⟨j,hj,l,hl,hne,he,hw,hb,ht⟩ := h
  rw [mul_sub] at ht
  have hpair : rowSize (W.term ω F j + W.term ω F l) ≤
      W.w j * (2 - 4*τ^2) * R := by
    rw [term,term,he,hw,← add_smul,← mul_add,rowSize_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.nonneg j hj)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pair_loss hτ ht) (W.nonneg j hj))
      (hF _) (rowSize_nonneg _) (mul_nonneg (W.nonneg j hj)
        ((norm_nonneg _).trans (pair_loss hτ ht)))
  have h₁ : rowSize (W.term ω F j + W.term ω F l) + 4*b*τ^2*R ≤ W.w j * R + W.w l * R := by
    rw [hw]
    linarith only [hpair,mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg τ) hR)]
  have h₂ := two_term_loss (W.term_le ω hF) hj hl hne h₁
  rw [← sum_mul,W.total,one_mul] at h₂
  unfold push
  linarith only [h₂]

end Stack
end PMix.Tower
