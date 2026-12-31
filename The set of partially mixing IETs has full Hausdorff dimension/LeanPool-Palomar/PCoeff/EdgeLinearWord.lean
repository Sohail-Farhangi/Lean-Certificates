module

public import PCoeff.EdgePull

/-! # Extending count separation to integer combinations of arbitrary letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem integer_word (i : Fin k) (m : ℤ) :
    ∃ a b : List (Fin k), ∀ z : Fin k → ℝ, cost z a - cost z b = m * z i := by
  have hn (z : Fin k → ℝ) (n : ℕ) : cost z (List.replicate n i) = n*z i := by
    simp [cost,dotProduct,copies,mul_comm]
  refine ⟨List.replicate m.toNat i,List.replicate (-m).toNat i,fun z ↦ ?_⟩
  rw [hn,hn,← sub_mul]
  congr 1
  exact_mod_cast (show (m.toNat:ℤ) - (-m).toNat = m by omega)

theorem linear_word {n : ℕ} (v : Fin n → Fin k) (m : Fin n → ℤ) :
    ∃ a b : List (Fin k), ∀ z : Fin k → ℝ,
      cost z a - cost z b = ∑ i, m i * z (v i) := by
  induction n with
  | zero => exact ⟨[],[],by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih (fun i ↦ v i.succ) (fun i ↦ m i.succ)
    obtain ⟨r,s,hr⟩ := integer_word (v 0) (m 0)
    refine ⟨r++a,s++b,fun z ↦ ?_⟩
    rw [Fin.sum_univ_succ,cost_add,cost_add,← hr,← h]
    ring

end Edge

end PMix.Fixed
