module

public import PMix.Rauzy
public import PMix.Exchange
public import PMix.SectionMap

/-!
# Realizing a labelled path by positive widths (§§2, 4)

Unnormalized widths are propagated by subtracting the loser's width from
the winner. This file proves, by induction for arbitrary labelled walks,
that the possible initial widths are exactly the matrix image of the open
positive cone. In particular the normalized Rauzy cylinder is precisely
the projective image of the positive simplex. The branch preserves
Hausdorff dimension on every subset of its domain.
-/

@[expose] public section
noncomputable section

open Matrix Finset PMix.SectionMap
open scoped Matrix

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α]
  {p q : Rows α} {e : Arrow α} {l : List (Arrow α)}

theorem Walk.det_product (h : Walk p l q) (R : Type*) [CommRing R] :
    (product R l).det = 1 := by
  induction h with
  | nil => simp [product]
  | @cons p q r e l he _ ih =>
    change (Matrix.transvection e.winner e.loser 1 * product R l).det = 1
    rw [det_mul, det_transvection_of_ne _ _ he.1, ih, one_mul]

theorem Walk.product_isUnit (h : Walk p l q) (R : Type*) [CommRing R] :
    IsUnit (product R l) := by
  rw [isUnit_iff_isUnit_det, h.det_product]
  exact isUnit_one

/-- The physical width update, with no rescaling and no reference
to the matrix formula. -/
def WidthStep (e : Arrow α) (x y : α → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ x e.loser < x e.winner ∧
  y e.winner = x e.winner - x e.loser ∧ ∀ i, i ≠ e.winner → y i = x i

def Widths : List (Arrow α) → (α → ℝ) → (α → ℝ) → Prop
  | [], x, y => (∀ i, 0 < x i) ∧ x = y
  | e :: l, x, y => ∃ z, WidthStep e x z ∧ Widths l z y

variable {x y : α → ℝ}

theorem Arrow.mul_winner (e : Arrow α) (y : α → ℝ) :
    (e.matrix ℝ *ᵥ y) e.winner = y e.winner + y e.loser := by
  simp [Arrow.matrix, Matrix.transvection, add_mulVec, single_mulVec]

theorem Arrow.mul_other (e : Arrow α) (y : α → ℝ) {i : α} (hi : i ≠ e.winner) :
    (e.matrix ℝ *ᵥ y) i = y i := by
  simp [Arrow.matrix, Matrix.transvection, add_mulVec, single_mulVec, hi]

theorem Arrow.mul_positive (e : Arrow α) (hy : ∀ i, 0 < y i) (i : α) :
    0 < (e.matrix ℝ *ᵥ y) i := by
  rcases eq_or_ne i e.winner with h|h
  · rw [h, mul_winner]
    exact add_pos (hy _) (hy _)
  · rw [mul_other _ _ h]
    exact hy _

theorem Step.width_iff (h : Step p e q) :
    WidthStep e x y ↔ (∀ i, 0 < y i) ∧ x = e.matrix ℝ *ᵥ y := by
  constructor
  · rintro ⟨hx,hw,hsub,hfix⟩
    constructor
    · intro i
      rcases eq_or_ne i e.winner with hh|hh
      · rw [hh,hsub]
        exact sub_pos.mpr hw
      · rw [hfix i hh]
        exact hx _
    · funext i
      rcases eq_or_ne i e.winner with hh|hh
      · rw [hh, Arrow.mul_winner, hsub, hfix _ h.1.symm, sub_add_cancel]
      · rw [Arrow.mul_other _ _ hh, hfix i hh]
  · rintro ⟨hy,rfl⟩
    refine ⟨e.mul_positive hy, ?_, ?_, fun i hi ↦ (e.mul_other y hi).symm⟩
    · rw [Arrow.mul_winner, Arrow.mul_other _ _ h.1.symm]
      exact lt_add_of_pos_left _ (hy _)
    · rw [Arrow.mul_winner, Arrow.mul_other _ _ h.1.symm, add_sub_cancel_right]

omit [DecidableEq α] [Fintype α] in
theorem Widths.positive (hw : Widths l x y) : ∀ i, 0 < x i := by
  cases l with
  | nil => exact hw.1
  | cons =>
    obtain ⟨_,h,_⟩ := hw
    exact h.1

theorem Walk.width_iff (h : Walk p l q) :
    Widths l x y ↔ (∀ i, 0 < y i) ∧ x = product ℝ l *ᵥ y := by
  induction h generalizing x with
  | nil =>
    simp only [Widths, product, List.map_nil, List.prod_nil, one_mulVec]
    exact ⟨fun ⟨hx,he⟩ ↦ ⟨he ▸ hx, he⟩,fun ⟨hy,he⟩ ↦ ⟨he.symm ▸ hy, he⟩⟩
  | @cons p q r e l he htail ih =>
    change (∃ z, WidthStep e x z ∧ Widths l z y) ↔
      (∀ i, 0 < y i) ∧ x = (e.matrix ℝ * product ℝ l) *ᵥ y
    rw [← mulVec_mulVec]
    constructor
    · rintro ⟨z,hz,ht⟩
      obtain ⟨hy,rfl⟩ := ih.mp ht
      exact ⟨hy,(he.width_iff.mp hz).2⟩
    · rintro ⟨hy,rfl⟩
      have hm := (ih.mpr ⟨hy,rfl⟩).positive
      exact ⟨_,he.width_iff.mpr ⟨hm,rfl⟩,ih.mpr ⟨hy,rfl⟩⟩

theorem Walk.product_pos (h : Walk p l q) (hy : ∀ i, 0 < y i) :
    ∀ i, 0 < (product ℝ l *ᵥ y) i :=
  (h.width_iff.mpr ⟨hy,rfl⟩).positive

section Projective

variable {d : ℕ} [NeZero d] {p q : Rows (Fin d)} {l : List (Arrow (Fin d))}
  {x y : Fin d → ℝ}

/-- A normalized initial exchange follows the prescribed path and ends
with relative widths y. The remaining physical length is the scale r. -/
def Branch (l : List (Arrow (Fin d))) (x y : Fin d → ℝ) : Prop :=
  Normalized x ∧ Normalized y ∧ ∃ r : ℝ, 0 < r ∧ Widths l x (r • y)

theorem Walk.mass_pos (h : Walk p l q) (hy : Normalized y) :
    0 < mass (product ℝ l) y :=
  Finset.sum_pos (fun i _ ↦ h.product_pos hy.1 i) univ_nonempty

theorem Walk.branch_iff (h : Walk p l q) :
    Branch l x y ↔ Normalized y ∧ x = project (product ℝ l) y := by
  constructor
  · rintro ⟨hx,hy,r,_,hw⟩
    have he := (h.width_iff.mp hw).2
    rw [mulVec_smul] at he
    have hs := hx.2
    rw [he] at hs
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
    have hr : r = (mass (product ℝ l) y)⁻¹ :=
      (eq_inv_of_mul_eq_one_left hs)
    exact ⟨hy, by rw [he, hr, project]⟩
  · rintro ⟨hy,rfl⟩
    have hm := h.mass_pos hy
    refine ⟨⟨fun i ↦ ?_, ?_⟩,hy,_,inv_pos.mpr hm,h.width_iff.mpr ⟨fun i ↦ ?_,?_⟩⟩
    · exact mul_pos (inv_pos.mpr hm) (h.product_pos hy.1 i)
    · simp only [project, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hm.ne'
    · exact mul_pos (inv_pos.mpr hm) (hy.1 i)
    · rw [mulVec_smul]
      rfl

theorem Walk.branch_image (h : Walk p l q) {s : Set (Fin d → ℝ)}
    (hs : ∀ y ∈ s, Normalized y) :
    {x | ∃ y ∈ s, Branch l x y} = project (product ℝ l) '' s := by
  ext x
  constructor
  · rintro ⟨y,hy,hb⟩
    exact ⟨y,hy,(h.branch_iff.mp hb).2.symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,h.branch_iff.mpr ⟨hs y hy,rfl⟩⟩

theorem Walk.dimH_branch (h : Walk p l q) {s : Set (Fin d → ℝ)}
    (hs : ∀ y ∈ s, Normalized y) :
    dimH {x | ∃ y ∈ s, Branch l x y} = dimH s := by
  rw [h.branch_image hs]
  have hinv := Matrix.nonsing_inv_mul (product ℝ l) (by rw [h.det_product]; exact isUnit_one)
  exact dimH_project_of_leftInverse hinv fun y hy ↦ ⟨(hs y hy).2,(h.mass_pos (hs y hy)).ne'⟩

end Projective

end PMix.Rauzy
