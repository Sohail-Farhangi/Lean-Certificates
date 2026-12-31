module

public import PMix.RauzyTiling

/-!
# Physical first returns on normalized Rauzy branches

For any labelled path with matrix M and normalized final widths y, take
x = My / |My|₁ and r = 1 / |My|₁. The original exchange with widths x
first returns on [0,r) as a rescaled copy of the exchange with widths y.
The final results are in the original `PMix.exchange` notation for
reversal loops, including the loops constructed in §4.1.
-/

@[expose] public section
noncomputable section
open Set PMix.SectionMap

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] {i : α} {t r : ℝ} {y : α → ℝ}

theorem position_smul (a : List α) (r : ℝ) (y : α → ℝ) (i : α) :
    position a (r • y) i = r * position a y i := by
  induction a with
  | nil => simp [position]
  | cons j a ih =>
    by_cases h : i = j <;> simp [position, h, ih, mul_add]

theorem piece_smul {a : List α} (hr : 0 < r) :
    r * t ∈ piece a (r • y) i ↔ t ∈ piece a y i := by
  rw [piece, piece, position_smul, Pi.smul_apply, smul_eq_mul, ← mul_add,
    mem_Ico, mem_Ico, mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]

variable [Fintype α] {p : Rows α}

theorem Rows.Valid.iet_smul (hp : p.Valid) (hr : 0 < r) (hy : ∀ i, 0 < y i)
    (ht : t ∈ piece p.top y i) : p.iet (r • y) (r * t) = r * p.iet y t := by
  have hpos : ∀ j, 0 < (r • y) j := fun j ↦ mul_pos hr (hy j)
  rw [hp.iet_apply hpos ((piece_smul hr).mpr ht), hp.iet_apply hy ht,
    position_smul, position_smul, mul_add, mul_sub]

section Normalized

variable {d : ℕ} [NeZero d] {p q : Rows (Fin d)} {l : List (Arrow (Fin d))}
  {y : Fin d → ℝ} {i : Fin d}

omit [NeZero d] in
theorem base_smul (hy : Normalized y) (r : ℝ) :
    base (r • y) = Ico 0 r := by
  simp only [base, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hy.2, mul_one]

theorem Walk.project_widths (h : Walk p l q) (hy : Normalized y) :
    Widths l (project (product ℝ l) y) ((mass (product ℝ l) y)⁻¹ • y) := by
  refine h.width_iff.mpr ⟨fun j ↦ mul_pos (inv_pos.mpr (h.mass_pos hy)) (hy.1 j), ?_⟩
  rw [Matrix.mulVec_smul]
  rfl

theorem Walk.project_return (h : Walk p l q) (hp : p.Valid) (hy : Normalized y)
    (ht : t ∈ piece q.top y i) :
    let x := project (product ℝ l) y
    let r := (mass (product ℝ l) y)⁻¹
    FirstReturn (p.iet x) (Ico 0 r) (r * t) (∑ j, product ℤ l j i).toNat
      (r * q.iet y t) := by
  have hr := inv_pos.mpr (h.mass_pos hy)
  have hf := h.first_return_column hp (h.project_widths hy) ((piece_smul hr).mpr ht)
  rw [base_smul hy, (h.valid hp).iet_smul hr hy.1 ht] at hf
  exact hf

end Normalized

end PMix.Rauzy

namespace PMix.Reversal

open PMix.Rauzy
variable {n : ℕ} {i : Fin (n+1)} {y : Fin (n+1) → ℝ}
  {l : List (Arrow (Fin (n+1)))} {t : ℝ}

theorem reversal_piece (y : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    piece (reversal n).top y i = src y i := by
  have hp := reversal_valid n
  have ht : (increasing n).Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  rw [piece, src, position_eq_cut 1 y hp.1 (fun j ↦ (hp.2.2 j).1) ht]

/-- The input and output transformations are the original interval exchanges.
All parameters are computed from the word and the final lengths. -/
theorem loop_first_return (h : Walk (reversal n) l (reversal n)) (hy : Normalized y)
    (ht : t ∈ src y i) :
    let x := project (product ℝ l) y
    let r := (mass (product ℝ l) y)⁻¹
    FirstReturn (exchange Fin.revPerm x) (Ico 0 r) (r * t)
      (∑ j, product ℤ l j i).toNat (r * exchange Fin.revPerm y t) := by
  rw [← reversal_piece] at ht
  simpa only [reversal_iet] using h.project_return (reversal_valid n) hy ht

theorem loop_visit_count (h : Walk (reversal n) l (reversal n)) (hy : Normalized y)
    (ht : t ∈ src y i) (j : Fin (n+1)) :
    let x := project (product ℝ l) y
    let r := (mass (product ℝ l) y)⁻¹
    (∑ k ∈ Finset.range (∑ a, product ℤ l a i).toNat,
      (src x j).indicator (fun _ ↦ (1 : ℤ)) ((exchange Fin.revPerm x)^[k] (r * t))) =
        product ℤ l j i := by
  rw [← reversal_piece] at ht
  have hv := h.visit_count (reversal_valid n) (h.project_widths hy)
    ((piece_smul (inv_pos.mpr (h.mass_pos hy))).mpr ht) j
  simpa only [reversal_iet, reversal_piece, ← itinerary_height, Int.toNat_natCast] using hv

end PMix.Reversal
