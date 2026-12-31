module

public import PCoeff.LoomVoid
public import PCoeff.LoomEqual

/-! # Preservation of relative order when neither closing interval sees a visit -/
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


theorem turn_le (hp : March T P d) (hl : March T L b) (hb : 0 ≤ b)
    (hv : Vacant L (P 0) d) (i j) (he : T (P i) ≤ T (L j)) :
    P (finRotate _ i) ≤ L (finRotate _ j) :=
  vacate hp hv _ _ (he.trans (hl.bounds hb j).1)

theorem separate (hp : March T P d) (hl : March T L b) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (h₁ : Vacant P (P 0) d) (h₂ : Vacant L (P 0) d)
    (h₃ : Vacant P (L 0) b) (h₄ : Vacant L (L 0) b) :
    ∀ i j, T (Sum.elim P L i) ≤ T (Sum.elim P L j) →
      Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) i) ≤
        Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) j) := by
  rintro (i|i) (j|j)
  · exact turn_le hp hp hd h₁ i j
  · exact turn_le hp hl hb h₂ i j
  · exact turn_le hl hp hd h₃ i j
  exact turn_le hl hl hb h₄ i j

end Thread

end Hinge

end Prism
end PMix.Fixed
