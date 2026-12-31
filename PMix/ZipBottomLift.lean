module

public import PMix.ZipSides
public import PMix.ZipParts

/-! # Crossing a new roof after a bottom win -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}

variable {w l : α}

namespace BottomStep
variable (T : BottomStep p q x y a b w l d) (C : Chart H P d p x a)
include T C

theorem lift_loser {u : ℝ} (hu : u ∈ Ico 0 (y l)) (t : ℝ) :
    P (L q y l+u) (roof p a w + t) = P (L p x l + u) t := by
  rw [T.real.moved,add_assoc,C.over w _ (T.real.part T.pos T.ne hu),
    ← add_assoc,T.real.adj]

theorem over (i : α) {u : ℝ} (hu : u ∈ Ico 0 (y i)) (t : ℝ) :
    P (L q y i+u) (roof q b i+t) = P (R q y i+u) t := by
  by_cases hi : i = l
  · subst i
    rw [T.higher,add_comm (roof p a l),add_assoc (roof p a w),T.lift_loser C hu,
      C.over l _ (T.real.subset T.old l hu),T.real.win]
  rw [T.real.win,T.real.lose _ hi,T.same hi]
  exact C.over i _ (T.real.subset T.old _ hu) t

end BottomStep
end PMix.Zip
