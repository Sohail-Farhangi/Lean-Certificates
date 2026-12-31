module

public import PCoeff.TorusPeriod

/-! # The two endpoint constraints on an induced rotation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}

variable (h : Axis p a b A A)


theorem period_pos (hx : ∀ i, 0 < x i) (A : List (Fin k)) (i : Fin k) :
    0 < period A i x := add_pos_of_pos_of_nonneg (hx _) (spanLen_nonneg _ hx)

include h

theorem under_a (hx : ∀ i, 0 < x i) (ht : t ∈ piece p.top x i)
    (he : t < x a) : i = a :=
  piece_unique hx ht (show t ∈ piece p.top x a from by
    rw [piece,(left_loc h x).1,zero_add]
    exact ⟨(piece_subset_base h.1.1 (fun i ↦ (h.1.2.2 i).1) hx i ht).1,he⟩)
    (h.1.2.2 i).1 (h.1.2.2 a).1

theorem above_b (hx : ∀ i, 0 < x i) (ht : t ∈ piece p.top x i)
    (he : period A a x ≤ t) : i = b :=
  piece_unique hx ht (show t ∈ piece p.top x b from by
    rw [piece,(right_loc h x).1,← full h]
    exact ⟨he,(piece_subset_base h.1.1 (fun i ↦ (h.1.2.2 i).1) hx i ht).2⟩)
    (h.1.2.2 i).1 (h.1.2.2 b).1

theorem step_room (hx : ∀ i, 0 < x i) (ht : t ∈ piece p.top x i)
    (he : t + gap a b A m n x ∈ base x) (hl : 0 < m+n) :
    (if i = b then 0 else 1) ≤ m ∧ (if i = a then 0 else 1) ≤ n := by
  rw [base,Set.mem_Ico,gap,full h] at he
  constructor
  · by_cases hm : m = 0
    · subst m
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      rw [Nat.cast_zero,zero_mul] at he
      rw [above_b h hx ht (by linarith only [he.1,le_mul_of_one_le_left (period_pos hx A a).le h₁])]
      simp
    split <;> omega
  by_cases hn : n = 0
  · subst n
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [Nat.cast_zero,zero_mul] at he
    have hh := le_mul_of_one_le_left (period_pos hx A b).le h₁
    unfold period at he hh
    rw [under_a h hx ht (by linarith only [he.2,hh])]
    simp
  split <;> omega

end Torus

end PMix.Fixed
