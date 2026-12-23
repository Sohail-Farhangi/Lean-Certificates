module
public import Witness.MomentPairs
/-! The placement bits come from independent uniform four-letter symbols. -/
@[expose] public section
noncomputable section
namespace Witness.Random
open Finset
abbrev Letter := Fin 4
abbrev Word (r : ℕ) := Fin r → Letter

def bit (u : Letter) : Bool := decide (u = 0)
def prob (a : Bool) : ℝ := if a then 1/4 else 3/4
def test (a b : Bool) (u v : Letter) : ℝ :=
  (if bit u = a ∧ bit v = b then (1 : ℝ) else 0) - prob a * prob b

theorem test_bound (a b u v) : |test a b u v| ≤ 1 := by
  unfold test
  split <;> cases a <;> cases b <;> norm_num [prob]

theorem test_zero (a b : Bool) : ∑ u : Letter, ∑ v : Letter, test a b u v = 0 := by
  simp only [Letter,Fin.sum_univ_four]
  cases a <;> cases b <;> norm_num [test,prob,bit]

theorem test_zero_shift (a b : Bool) (x y : Letter) :
    ∑ u : Letter, ∑ v : Letter, test a b (x+u) (y+v) = 0 := by
  rw [← test_zero a b]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u =>
    Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl

variable {r : ℕ}

def read (w : Word r) (i : ℕ) : Letter := if h : i < r then w ⟨i,h⟩ else 0

def change (r i j : ℕ) (u v : Letter) : Equiv.Perm (Word r) :=
  Equiv.addRight (fun k => if k.val = i then u else if k.val = j then v else 0)

theorem change_at {i j : ℕ} (hi : i < r) (hj : j < r) (hn : i ≠ j)
    (w : Word r) (u v : Letter) :
    read (change r i j u v w) i = read w i + u ∧
    read (change r i j u v w) j = read w j + v := by
  simp [change,read,hi,hj,Ne.symm hn]

theorem change_away {i j k : ℕ} (h : k ≠ i) (h' : k ≠ j)
    (w : Word r) (u v : Letter) :
    read (change r i j u v w) k = read w k := by
  by_cases hk : k < r <;> simp [change,read,h,h',hk]

def score (r d : ℕ) (a b : Bool) (i : ℕ) (w : Word r) : ℝ :=
  test a b (read w i) (read w (i+d))

theorem balanced {i d : ℕ} (hd : 0 < d) (hi : i+d < r) (a b : Bool)
    (F : Word r → ℝ) (hF : ∀ x u v, F (change r i (i+d) u v x) = F x) :
    ∑ x, F x * score r d a b i x = 0 := by
  let G := fun x => F x * score r d a b i x
  have he (u v : Letter) : ∑ x, G (change r i (i+d) u v x) = ∑ x, G x :=
    Fintype.sum_equiv (change r i (i+d) u v) _ _ fun _ => rfl
  have h : ∑ x, ∑ u : Letter, ∑ v : Letter, G (change r i (i+d) u v x) = 0 := by
    apply sum_eq_zero
    intro x _
    have hs (u v : Letter) : G (change r i (i+d) u v x) =
        F x * test a b (read x i + u) (read x (i+d) + v) := by
      obtain ⟨hu,hv⟩ := change_at (i := i) (by omega) hi (by omega) x u v
      unfold G score
      rw [hF,hu,hv]
    simp_rw [hs,← mul_sum,test_zero_shift,mul_zero]
  rw [sum_comm] at h
  have hh (u) : ∑ x, ∑ v : Letter, G (change r i (i+d) u v x) =
      ∑ _v : Letter, ∑ x, G x := by rw [sum_comm]; simp_rw [he]
  simp_rw [hh] at h
  simpa [Letter,G] using h
end Witness.Random
