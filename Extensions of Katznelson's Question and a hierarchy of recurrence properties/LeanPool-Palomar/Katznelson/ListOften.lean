module
public import Katznelson.ListMean

/-! Failure fractions, a union bound over an arbitrary finite index set and conversion from cardinality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : X → Prop} {r s : ℝ}

open scoped Classical

def miss (p : Prop) : ℝ := if p then 0 else 1

theorem miss_of {p : Prop} (h : p) : miss p = 0 := ite_eq_left h
theorem miss_not {p : Prop} (h : ¬p) : miss p = 1 := ite_eq_right h
theorem miss_pos (p : Prop) : 0 ≤ miss p := by unfold miss; split <;> norm_num

def Often (r : ℝ) (p : X → Prop) := E (fun i => miss (p i)) ≤ r

theorem Often.mono (h : Often r p) (g : ∀ i, p i → q i) : Often r q := by
  refine le_trans (E_mono ?_) h
  intro i
  by_cases hi : q i
  · rw [miss_of hi]; exact miss_pos _
  rw [miss_not hi,miss_not (mt (g i) hi)]

theorem Often.weaken (h : Often r p) (e : r ≤ s) : Often s p := le_trans h e

theorem Often.both (h : Often r p) (k : Often s q) :
    Often (r+s) (fun i => p i ∧ q i) := by
  unfold Often at *
  refine le_trans (E_mono (g:=fun i => miss (p i) + miss (q i)) ?_) ?_
  · intro i
    by_cases hp : p i <;> by_cases hq : q i <;> simp [miss,hp,hq]
  rw [E_add]
  exact add_le_add h k

theorem simultaneous (f : Y → X → Prop) (h : ∀ j, Often r (f j)) :
    Often (Fintype.card Y * r) (fun i => ∀ j, f j i) := by
  unfold Often at *
  refine le_trans (E_mono (g:=fun i => ∑ j, miss (f j i)) ?_) ?_
  · intro i
    by_cases hi : ∀ j, f j i
    · rw [miss_of hi]
      exact sum_nonneg (fun _ _ => miss_pos _)
    rw [miss_not hi]
    push Not at hi
    obtain ⟨j,hj⟩ := hi
    exact (miss_not hj).symm.le.trans (single_le_sum (f:=fun j => miss (f j i))
      (fun _ _ => miss_pos _) (mem_univ j))
  rw [E_sum (fun j i => miss (f j i))]
  simpa using sum_le_sum (s:=univ) (fun j _ => h j)

theorem by_count [Nonempty X] (h : ∀ s : Finset X, (∀ i ∈ s, ¬p i) →
    (s.card:ℝ) ≤ r * Fintype.card X) : Often r p := by
  rw [Often,E,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)]
  let s := univ.filter (fun i => ¬p i)
  have he (i : X) : miss (p i) = if ¬p i then 1 else 0 := by
    by_cases hi : p i <;> simp [miss,hi]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h s (fun _ hi => (mem_filter.mp hi).2)

end Katznelson.Lists
end
