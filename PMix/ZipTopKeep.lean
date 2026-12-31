module

public import PMix.ZipTopAlong
public import PMix.ZipTopWest

/-! # All chart identities survive a top win -/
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

theorem keep : Chart H P d q y b := by
  constructor
  · intro i
    by_cases hi : i = l
    · rw [hi,T.higher]
      exact add_pos (C.pos _) (C.pos _)
    rw [T.same hi]
    exact C.pos _
  · intro i
    rw [T.aux.win]
    exact C.above _
  · intro i
    by_cases hi : i = l
    · rw [hi,T.shifted]
      exact sub_nonpos.mpr ((C.below l).trans (C.pos w).le)
    rw [T.aux.lose i hi]
    exact C.below _
  · exact fun i _ hu t ↦ T.over C i hu t
  · exact fun i _ _ _ hu hs ht ↦ T.along C i hu hs ht
  · intro i t ht
    rw [T.aux.win] at ht
    rw [T.real.win]
    exact C.top _ _ ht
  · intro i t ht
    by_cases hi : i = l
    · subst i
      exact T.bottom C ht
    rw [T.aux.lose i hi] at ht
    rw [T.real.lose i hi]
    exact C.bottom _ _ ht

end TopStep
end PMix.Zip
