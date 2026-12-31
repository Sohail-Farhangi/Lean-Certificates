module

public import PCoeff.CordWeight

/-! # Initial-segment weights count precisely a prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem cut_count (J : Fin n → Fin k) (r : ℕ) :
    census J (fun i ↦ if i.val < r then 1 else 0) = vector ((List.ofFn J).take r) := by
  induction n generalizing r with
  | zero => ext; simp [census,vector,visits]
  | succ n ih =>
    cases r with
    | zero => ext; simp [census,vector,visits]
    | succ r =>
      rw [List.ofFn_succ,List.take_succ_cons,cons_vector,vector_one,← ih]
      funext i
      rw [census,Fin.sum_univ_succ,Pi.add_apply,census]
      simp only [Fin.val_zero,Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff,
        Pi.single_apply,eq_comm]

end Thread

end Hinge

end Prism
end PMix.Fixed
