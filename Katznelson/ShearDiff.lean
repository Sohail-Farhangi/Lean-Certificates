module
public import Katznelson.ShearMiss

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

/-- Forward difference in time, with stride n. -/
def jump (n : ℕ) (f : Stream) : Stream := fun t => f (t+n) - f t

theorem jump_sum (n r m : ℕ) (f : ℕ → Stream) :
    (jump n)^[r] (∑ j ∈ Finset.range m, f j) =
    ∑ j ∈ Finset.range m, (jump n)^[r] (f j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply',ih]
    simp only [iterate_succ_apply']
    funext t
    simp only [jump,Finset.sum_apply,Finset.sum_sub_distrib]

def coord (α : UnitAddCircle) (x : Stream) (i : ℕ) : Stream :=
  fun t => (step α)^[t] x i

theorem jump_coord (α : UnitAddCircle) (x : Stream) (i n : ℕ) :
    jump n (coord α x (i+1)) =
      ∑ j ∈ Finset.range n, coord α ((step α)^[j] x) i := by
  funext t
  induction n with
  | zero => simp [jump]
  | succ n ih =>
    rw [Finset.sum_range_succ,Pi.add_apply,← ih]
    simp only [jump,coord,← iterate_add_apply,Nat.add_succ,iterate_succ_apply',step]
    abel

theorem jump_formula (α : UnitAddCircle) (x : Stream) (i n : ℕ) :
    (jump n)^[i+1] (coord α x i) = (fun _ => n^(i+1) • α) := by
  induction i generalizing x with
  | zero =>
    funext t
    change (step α)^[t+n] x 0 - (step α)^[t] x 0 = n^(0+1) • α
    rw [first,first,add_smul,pow_one]
    abel
  | succ i ih =>
    rw [iterate_succ_apply,jump_coord,jump_sum]
    simp only [ih,Finset.sum_const,Finset.card_range]
    funext t
    rw [Pi.smul_apply,smul_smul,← pow_succ']

theorem jump_small {k n t : ℕ} {f : Stream} {δ : ℝ}
    (h : ∀ i ≤ k, ‖f (t+i*n)‖ < δ) :
    ‖(jump n)^[k] f t‖ < 2^k * δ := by
  induction k generalizing t with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    have h₀ := ih (t := t) (fun i hi => h i (Nat.le_succ_of_le hi))
    have h₁ := ih (t := t+n) (fun i hi => by
      rw [show t+n+i*n = t+(i+1)*n by ring]
      exact h _ (Nat.succ_le_succ hi))
    rw [iterate_succ_apply',jump]
    refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [pow_succ]
    linarith

theorem no_box (s : ℕ) (α : ℝ) {n : ℕ} (hn : n ∈ band (s+1) α) (x : Stream) :
    ¬ ∀ i ≤ s+1, ‖(step (α : UnitAddCircle))^[i*n] x s‖ <
      ((1:ℝ)/4)/2^(s+1) := by
  intro h
  have ht := jump_small (t := 0) (k := s+1) (n := n) (f := coord ↑α x s)
    (δ := ((1:ℝ)/4)/2^(s+1)) (fun i hi => by simpa only [coord,zero_add] using h i hi)
  rw [jump_formula,mul_div_cancel₀ _ (by positivity),← AddCircle.coe_nsmul,
    nsmul_eq_mul,Nat.cast_pow] at ht
  exact ht.not_ge hn.2

end Katznelson.Steps.Skew
end
