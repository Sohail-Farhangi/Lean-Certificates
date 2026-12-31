module

public import PCoeff.LoomCount

/-! # Two cyclic words encoded by one coloring -/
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


def palette : Fin (n+1) ⊕ Fin (m+1) → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)

def mix (P : Fin (n+1) → ℝ) (L : Fin (m+1) → ℝ)
    (I : Fin (n+1) → Fin k) (J : Fin (m+1) → Fin k) :=
  tint (samples (Sum.elim I J) (Sum.elim P L)) palette

theorem colors :
    count true (mix P L I J) = vector (List.ofFn I) ∧
      count false (mix P L I J) = vector (List.ofFn J) := by
  constructor <;> funext i <;> rw [mix,tint_count,vector_eq,Fintype.sum_sum_type] <;>
    simp [palette]

theorem joined (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hy : Function.Injective (Sum.elim P L))
    (he : ∀ i j, p.iet x (Sum.elim P L i) ≤ p.iet x (Sum.elim P L j) →
      Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) i) ≤
        Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) j)) :
    Agree p (mix P L I J) := by
  have hh (i) : Sum.elim P L i ∈ piece p.top x (Sum.elim I J i) := by
    cases i with
    | inl j => exact ha j
    | inr j => exact hb j
  exact (invariant hp hx hh hy _ he palette).mpr (by intro i; cases i <;> rfl)

end Thread

end Hinge

end Prism
end PMix.Fixed
