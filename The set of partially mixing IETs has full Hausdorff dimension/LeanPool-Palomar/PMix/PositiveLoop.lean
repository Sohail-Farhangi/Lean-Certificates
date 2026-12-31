module

public import PMix.LoopProducts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An explicit positive product of reversal loops (§4.2)

At the matrix level, positivity of W does not require the Zariski density
argument. The complete top tour has a positive last row. Prepending the
detour through a bottom win of i brings that row into row i, and no later
operation decreases any entry.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix

namespace PMix.Reversal

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d n : ℕ}

private theorem block_nonneg (w : Fin d) (S : Finset (Fin d)) (i j : Fin d) :
    (0 : R) ≤ block R w S i j := by
  simp only [block, of_apply]
  split <;> simp

private theorem block_increases (w : Fin d) (S : Finset (Fin d))
    {A : Matrix (Fin d) (Fin d) R} (ha : ∀ i j, 0 ≤ A i j) (i j : Fin d) :
    A i j ≤ ((1 + block R w S) * A) i j := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ ↦
    mul_nonneg (block_nonneg ..) (ha k j))

private theorem block_copies (w : Fin d) (S : Finset (Fin d))
    {A : Matrix (Fin d) (Fin d) R} (ha : ∀ i j, 0 ≤ A i j)
    {k : Fin d} (hk : k ∈ S) (j : Fin d) :
    A k j ≤ ((1 + block R w S) * A) w j := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  refine le_trans ?_ (le_add_of_nonneg_left (ha w j))
  have h : block R w S w k = 1 := by simp [block, hk]
  simpa only [h, one_mul] using
    single_le_sum (f := fun a ↦ block R w S w a * A a j)
      (fun a _ ↦ mul_nonneg (block_nonneg ..) (ha a j)) (mem_univ k)

theorem detour_increases (i : Fin (n+1))
    {A : Matrix (Fin (n+1)) (Fin (n+1)) R} (ha : ∀ k j, 0 ≤ A k j)
    (k j : Fin (n+1)) : A k j ≤ (detour R i * A) k j ∧
      (i < Fin.last n → A (Fin.last n) j ≤ (detour R i * A) i j) := by
  let w := Fin.last n
  let B := topEnd R i * A
  have hab (u v) : A u v ≤ B u v := by
    unfold B
    rw [topEnd_eq]
    exact block_increases _ _ ha u v
  have hb (u v) : 0 ≤ B u v := (ha u v).trans (hab u v)
  let C := bottomSweep R i * B
  have hbc (u v) : B u v ≤ C u v := by
    unfold C
    rw [bottomSweep_eq]
    exact block_increases _ _ hb u v
  have hc (u v) : 0 ≤ C u v := (hb u v).trans (hbc u v)
  have hcd (u v) : C u v ≤ (detour R i * A) u v := by
    rw [detour, Matrix.mul_assoc, Matrix.mul_assoc, topStart_eq]
    exact block_increases _ _ hc u v
  refine ⟨(hab k j).trans ((hbc k j).trans (hcd k j)), fun hi ↦ ?_⟩
  refine (hab w j).trans (le_trans ?_ (hcd i j))
  unfold C
  rw [bottomSweep_eq]
  exact block_copies _ _ hb (mem_Ioi.mpr hi) j

variable (R)

/-- A concrete choice of the loop W. -/
def positiveLoop (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  (((Iio (Fin.last n)).sort (· ≤ ·)).map (detour R)).prod * topLoop R n

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem topLoop_last_row (n : ℕ) (j : Fin (n+1)) : topLoop R n (Fin.last n) j = 1 := by
  rw [topLoop, topStart_eq, Matrix.add_apply, Matrix.one_apply, block, of_apply]
  simp only [mem_Iio]
  rcases eq_or_lt_of_le (Fin.le_last j) with h|h
  · subst j
    simp
  · simp [h, h.ne']

theorem product_lower_bound (l : List (Fin (n+1))) (i j : Fin (n+1)) :
    0 ≤ ((l.map (detour R)).prod * topLoop R n) i j ∧
    (i = Fin.last n ∨ i ∈ l → 1 ≤ ((l.map (detour R)).prod * topLoop R n) i j) := by
  induction l generalizing i j with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul]
    constructor
    · rw [topLoop, topStart_eq, Matrix.add_apply]
      exact add_nonneg (by simp only [Matrix.one_apply]; split <;> simp) (block_nonneg ..)
    · intro h
      rw [show i = Fin.last n by simpa using h, topLoop_last_row]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have ha (u v) := (ih u v).1
    have hinc := detour_increases k ha i j
    refine ⟨(ha i j).trans hinc.1, fun h ↦ ?_⟩
    by_cases hi : i = Fin.last n
    · exact ((ih i j).2 (Or.inl hi)).trans hinc.1
    rcases List.mem_cons.mp (h.resolve_left hi) with hki|hi'
    · subst k
      exact ((ih (Fin.last n) j).2 (Or.inl rfl)).trans (hinc.2 (lt_of_le_of_ne (Fin.le_last _) hi))
    · exact ((ih i j).2 (Or.inr hi')).trans hinc.1

theorem positiveLoop_pos (n : ℕ) (i j : Fin (n+1)) : 0 < positiveLoop R n i j := by
  refine zero_lt_one.trans_le
    ((product_lower_bound R ((Iio (Fin.last n)).sort (· ≤ ·)) i j).2 ?_)
  simpa only [mem_sort, mem_Iio] using eq_or_lt_of_le (Fin.le_last i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem positiveLoop_symplectic (n : ℕ) :
    (positiveLoop R n)ᵀ * form R (n+1) * positiveLoop R n = form R (n+1) := by
  have hh (l : List (Fin (n+1))) (hl : ∀ i ∈ l, i < Fin.last n) :
      (l.map (detour R)).prodᵀ * form R (n+1) * (l.map (detour R)).prod = form R (n+1) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact symplectic_mul R (detour_symplectic R (hl i List.mem_cons_self))
        (ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
  unfold positiveLoop
  exact symplectic_mul R (hh _ (fun i hi ↦ by simpa only [mem_sort, mem_Iio] using hi)) (topLoop_symplectic R n)

end PMix.Reversal
