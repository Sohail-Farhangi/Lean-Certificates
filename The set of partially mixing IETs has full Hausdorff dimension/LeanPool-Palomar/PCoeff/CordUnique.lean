module

public import PCoeff.CordWalk

/-! # No repeated sample in a path with strict final drop -/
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

theorem Drops.inj (hc : Drops P d φ T) (h : March T P d) (hd : 0 < d) :
    Function.Injective P := by
  have sep {i j : Fin (n+1)} (hlt : i < j) (he : P i = P j) : False := by
    let u := n+1-j.val
    have hl : i.val < j.val := hlt
    let m : Fin (n+1) := ⟨u+i.val,by unfold u; omega⟩
    apply hc.misses h hd m
    rw [march_deck h m,show m.val = u+i.val by rfl,Function.iterate_add_apply,← march_deck h,
      he,march_deck h j,← Function.iterate_add_apply,show u+j.val = n+1 by unfold u; omega,
      Function.iterate_succ_apply',← show P (Fin.last n) = T^[n] (P 0) from march_deck h _,h.2]

  intro i j hij
  exact le_antisymm (le_of_not_gt fun h ↦ sep h hij.symm) (le_of_not_gt fun h ↦ sep h hij)

end Thread

end Hinge

end Prism
end PMix.Fixed
