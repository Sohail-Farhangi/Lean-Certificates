module
public import Revision.Rows
public import Revision.DualPhase

/-! Moving one unit of weight from the reserved row to a new row. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Spin

variable {m q : ℕ} [NeZero m] {i j : Fin q} {a v : ℂ}

def Weight (m : ℕ) (A : Spin → SU q) (i : Fin q) (a : ℂ) :=
  ∀ x k, (A (rot (root m)*x)).val i k = a*(A x).val i k

theorem cancel (ha : a^m = 1) : conj a * a = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm ha,one_pow,
    Complex.ofReal_one]

theorem change_weights (h : i ≠ j) (ha : a^m = 1) (hv : v^m = 1)
    {A : Spin → SU q} (hA : Continuous A) (hi : Weight m A i 1) (hj : Weight m A j v) :
    ∃ B : Spin → SU q, Continuous B ∧ Weight m B i a ∧ Weight m B j (v/a) ∧
      ∀ l, l ≠ i → l ≠ j → ∀ z, Weight m A l z → Weight m B l z := by
  have hb : (v/a)^m = 1 := by rw [div_pow,hv,ha,div_one]
  have h₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm ha]; exact one_ne_zero)
  have hv' : conj a * v = v/a := by
    rw [eq_div_iff h₀,mul_right_comm,cancel ha,one_mul]
  have he : conj (v/a) * v = a := by
    calc
      _ = conj (v/a) * (v/a * a) := by rw [div_mul_cancel₀ _ h₀]
      _ = _ := by rw [← mul_assoc,cancel hb,one_mul]
  obtain ⟨f,g,hf,hg,hfg,rf,rg⟩ := dual_phase ha hb
  let S := slot h
  let U (x : Spin) := givens (f x) (g x) (hfg x)
  let B (x : Spin) := S.atPair (U x) * A x
  have h₁ (x : Spin) (k : Fin q) : (B x).val i k =
      f x * (A x).val i k + -conj (g x) * (A x).val j k := S.row (U x) (A x) 0 k
  have h₂ (x : Spin) (k : Fin q) : (B x).val j k =
      g x * (A x).val i k + conj (f x) * (A x).val j k := S.row (U x) (A x) 1 k
  refine ⟨B,(S.cont.comp (givens_cont hf hg hfg)).mul hA,?_,?_,?_⟩
  · intro x k
    rw [h₁,h₁,rf,rg,hi,hj,map_mul]
    linear_combination -conj (g x) * (A x).val j k * he
  · intro x k
    rw [h₂,h₂,rf,rg,hi,hj,map_mul]
    linear_combination conj (f x) * (A x).val j k * hv'
  intro l hli hlj z hz x k
  unfold B
  rw [S.other _ _ l k ⟨hli,hlj⟩, S.other _ _ l k ⟨hli,hlj⟩,hz]

end Katznelson.CentralShift
end
