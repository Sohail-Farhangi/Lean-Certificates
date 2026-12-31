module

public import PCoeff.RankPiece

/-! # The common coupling survives passage to the bottom row -/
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

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}


theorem aligned_out (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ha : ∀ i, f i ∈ piece p.top x (A' i)) (hb : ∀ i, g i ∈ piece p.top x (A' i))
    (hg : Aligned f g) : Aligned (p.iet x ∘ f) (p.iet x ∘ g) := by
  intro i j hij
  change p.iet x (f i) < p.iet x (f j) at hij
  change p.iet x (g i) ≤ p.iet x (g j)
  by_cases he : A' i = A' j
  · rw [hp.iet_apply hx (ha i),hp.iet_apply hx (ha j),he] at hij
    rw [hp.iet_apply hx (hb i),hp.iet_apply hx (hb j),he]
    exact add_le_add_left (hg _ _ (lt_of_add_lt_add_right hij)) _
  have hh := ordered hp.2.1 hx (hp.2.2 _).2 (hp.2.2 _).2 he
    (arrives hp hx (ha i)) (arrives hp hx (ha j)) hij.le
  exact (arrives hp hx (hb i)).2.le.trans (hh.trans (arrives hp hx (hb j)).1)

theorem step_diff (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x i) :
    p.iet x b - p.iet x a = b - a := by
  rw [hp.iet_apply hx ha,hp.iet_apply hx hb,add_sub_add_right_eq_sub]

end Rank

end Hinge

end Prism
end PMix.Fixed
