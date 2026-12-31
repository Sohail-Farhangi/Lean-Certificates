module

public import PMix.ZipTopLift
public import PMix.ZipParts

/-! # Horizontal motion in each new rectangle after a top win -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}

variable {w l : α}

namespace TopStep
variable (T : TopStep p q x y a b w l d) (C : Chart H P d p x a)
include T C

theorem along (i : α) {u s t : ℝ} (hu : u ∈ Ico 0 (y i)) (hs : u+s ∈ Ico 0 (y i))
    (ht : t ∈ Ico 0 (roof q b i)) :
    H.move s (P (L q y i + u) t) = P (L q y i + (u+s)) t := by
  by_cases hi : i = l
  · subst i
    rw [T.higher] at ht
    rcases lt_or_ge t (roof p a l) with h|h
    · rw [T.real.win]
      exact C.along l u s t (T.real.subset T.old _ hu) (T.real.subset T.old _ hs) ⟨ht.1,h⟩
    rw [← add_sub_cancel (roof p a l) t,T.lift_loser C hu,T.lift_loser C hs,
      ← add_assoc (y w)]
    exact C.along w _ s _ (T.real.part T.pos T.ne hu)
      (by rw [add_assoc]; exact T.real.part T.pos T.ne hs)
      ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩
  rw [T.same hi] at ht
  rw [T.real.win]
  exact C.along i _ _ _ (T.real.subset T.old _ hu) (T.real.subset T.old _ hs) ht

end TopStep
end PMix.Zip
