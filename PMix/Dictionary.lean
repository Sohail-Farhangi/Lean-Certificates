module

public import PMix.ScheduleCounts
public import PMix.Exponential

/-! The independent law on the prescribed schedule and the cost of forced letters. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PMix.Tree

structure Dictionary (A : Type*) [Fintype A] where
  free : A → ℝ
  pos : ∀ i, 0 < free i
  total : ∑ i, free i = 1
  period : A

namespace Dictionary
variable {A : Type*} [Fintype A] (D : Dictionary A) (f : ℕ → Prop)

def step (j : ℕ) (i : A) : ℝ :=
  if f j then if i = D.period then 1 else 0 else D.free i

theorem step_nonneg (j : ℕ) (i : A) : 0 ≤ D.step f j i := by
  unfold step
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact (D.pos _).le

theorem step_sum (j : ℕ) : ∑ i, D.step f j i = 1 := by
  by_cases h : f j <;> simp [step, h, D.total]

def mass : List A → ℝ :=
  List.reverseRec (motive := fun _ => ℝ) 1 (fun w i m ↦ m * D.step f w.length i)

@[simp] theorem nil : D.mass f [] = 1 := by simp [mass]

@[simp] theorem append (w : List A) (i : A) :
    D.mass f (w ++ [i]) = D.mass f w * D.step f w.length i := by simp [mass]

theorem mass_nonneg (w : List A) : 0 ≤ D.mass f w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => rw [append]; exact mul_nonneg ih (D.step_nonneg f _ _)

theorem consistent (w : List A) : ∑ i : A, D.mass f (w ++ [i]) = D.mass f w := by
  simp only [append, ← mul_sum, step_sum, mul_one]

def law (bad : ℕ → List A → Prop) : Avoidance A :=
  ⟨D.mass f, D.nil f, D.mass_nonneg f, bad⟩

def used (f : ℕ → Prop) (n : ℕ) : ℕ := ((range n).filter f).card

theorem used_succ (n : ℕ) : used f (n+1) = used f n + if f n then 1 else 0 := by
  unfold used
  by_cases h : f n <;> simp [range_add_one, filter_insert, h]

/-- Per-letter distortion relative to the mass of the whole child cylinder,
so distortion is charged at most once at each step. -/
theorem mass_bound (V : List A → ℝ) (C B : ℝ) (hroot : 1 ≤ V [])
    (hstep : ∀ w : List A, ∀ i : A, V w * D.step f w.length i ≤
      Real.exp (C + if f w.length then B else 0) * V (w ++ [i]))
    (w : List A) :
    D.mass f w ≤ Real.exp (C * w.length + B * used f w.length) * V w := by
  induction w using List.reverseRecOn with
  | nil => simpa [used] using hroot
  | append_singleton w i ih =>
    rw [append]
    refine (mul_le_mul_of_nonneg_right ih (D.step_nonneg f _ _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hstep w i) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, used_succ]
    by_cases hf : f w.length <;> simp only [hf, ite_true, ite_false, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero] <;> congr 2 <;> ring

theorem prefix_bound {δ : ℝ} {C₀ : ℕ} {P : ℕ → ℕ} {R : Set (ℕ × ℕ)}
    (h : Schedule.Sparse δ C₀ P R)
    (V : List A → ℝ) (C B ξ : ℝ) (hB : 0 ≤ B) (hroot : 1 ≤ V []) (hv : ∀ w, 0 ≤ V w)
    (hstep : ∀ w : List A, ∀ i : A, V w *
        D.step (Schedule.forced Schedule.dyadic P R) w.length i ≤
      Real.exp (C + if Schedule.forced Schedule.dyadic P R w.length then B else 0) *
        V (w ++ [i]))
    (w : List A) :
    Real.exp ξ ^ w.length * D.mass (Schedule.forced Schedule.dyadic P R) w ≤
      Real.exp ((ξ+C+B*δ) * w.length) * V w := by
  let f := Schedule.forced Schedule.dyadic P R
  have hcount : (used f w.length : ℝ) ≤ δ * w.length := by
    simpa only [used, f, Schedule.sites, Nat.zero_add, range_eq_Ico] using h.initial w.length
  refine (mul_le_mul_of_nonneg_left (D.mass_bound f V C B hroot hstep w)
    (pow_nonneg (Real.exp_pos _).le _)).trans ?_
  rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hv w)
  linarith only [mul_le_mul_of_nonneg_left hcount hB]

end Dictionary
end PMix.Tree
