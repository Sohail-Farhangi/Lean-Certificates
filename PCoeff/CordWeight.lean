module

public import PCoeff.CordSum
public import PCoeff.CordCensus

/-! # Weights of the two ordered paths before and after selecting the first layer -/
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


def weights (n m : ℕ) (c : ℝ) : Fin (n+1) ⊕ Fin (m+1) → ℝ :=
  Sum.elim (fun _ ↦ -c) (fun _ ↦ 1)

def masked (n : ℕ) (B' : Fin (m+1) → ℝ) : Fin (n+1) ⊕ Fin (m+1) → ℝ :=
  Sum.elim (fun _ ↦ -1) B'

theorem weights_acc (P : Fin (n+1) → ℝ) (L : Fin (m+1) → ℝ) (c t : ℝ) :
    acc (Sum.elim P L) (weights n m c) t = level P L c t := by
  rw [acc,Fintype.sum_sum_type,level,scan,scan,sub_eq_neg_add,← neg_mul,Finset.mul_sum]
  simp only [weights,Sum.elim_inl,Sum.elim_inr,mul_one,mul_zero,below,mul_ite]
  congr 1

theorem weights_count (I : Fin (n+1) → Fin k) (J : Fin (m+1) → Fin k) (c : ℝ) :
    census (Sum.elim I J) (weights n m c) =
      vector (List.ofFn J) - c • vector (List.ofFn I) := by
  funext i
  rw [census,Fintype.sum_sum_type,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vector_eq,vector_eq,
    sub_eq_neg_add,← neg_mul,Finset.mul_sum]
  simp only [weights,Sum.elim_inl,Sum.elim_inr,mul_one,mul_zero,mul_ite]
  congr 1

theorem masked_count (I : Fin (n+1) → Fin k) (J : Fin (m+1) → Fin k) (B' : Fin (m+1) → ℝ) :
    census (Sum.elim I J) (masked n B') =
      census J B' - vector (List.ofFn I) := by
  funext i
  rw [census,Fintype.sum_sum_type,Pi.sub_apply,vector_eq,sub_eq_neg_add,← Finset.sum_neg_distrib]
  simp only [masked,census,Sum.elim_inl,Sum.elim_inr]
  congr 1; apply Finset.sum_congr rfl; intros; split <;> simp_all

end Thread

end Hinge

end Prism
end PMix.Fixed
