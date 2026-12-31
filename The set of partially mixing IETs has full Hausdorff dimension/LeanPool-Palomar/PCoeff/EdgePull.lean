module

public import PCoeff.EdgeCount
public import PCoeff.EdgeSeparate

/-! # Signed visit counts are stable under inverse Rauzy induction -/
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


theorem copies (i j : Fin k) (n : ℕ) :
    vector (List.replicate n i) j = if j = i then (n:ℝ) else 0 := by
  induction n with
  | zero => simp [vector,visits]
  | succ n ih =>
    rw [List.replicate_succ,cons_vector,Pi.add_apply,ih]
    by_cases h : j = i
    · simp [h,vector,visits,add_comm]
    simp [h,Ne.symm h,vector,visits]

theorem natural_vector (u : List (Fin k)) (i : Fin k) : ∃ n : ℕ, (n:ℝ) = vector u i := by
  induction u with
  | nil => exact ⟨0,by simp [vector,visits]⟩
  | cons j u ih =>
    obtain ⟨n,hn⟩ := ih
    rw [cons_vector,Pi.add_apply,← hn]
    by_cases h : j = i
    · exact ⟨n+1,by simp [h,vector,visits,add_comm]⟩
    exact ⟨n,by simp [vector,visits,h]⟩

theorem pull_visit (h : Step p e q) (u w : List (Fin k)) :
    ∃ a b : List (Fin k),
      e.matrix ℝ *ᵥ (vector a-vector b) = vector u-vector w := by
  obtain ⟨m,hm⟩ := natural_vector u e.loser
  obtain ⟨n,hn⟩ := natural_vector w e.loser
  refine ⟨u ++ List.replicate n e.winner,
    w ++ List.replicate m e.winner,?_⟩
  rw [append_vector,append_vector]
  funext i
  rcases eq_or_ne i e.winner with he|he
  · rw [he,e.mul_winner]
    simp only [Pi.sub_apply,Pi.add_apply,copies,ite_true,ite_eq_right h.1.symm,hm,hn]
    ring
  rw [e.mul_other _ he]
  simp only [Pi.sub_apply,Pi.add_apply,copies,ite_eq_right he,add_zero]

end Edge

end PMix.Fixed
