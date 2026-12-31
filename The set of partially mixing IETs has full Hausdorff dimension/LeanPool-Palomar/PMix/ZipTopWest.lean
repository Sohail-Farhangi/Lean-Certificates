module

public import PMix.ZipSides
public import PMix.ZipParts

/-! # Transport of the single new bottom cut -/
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

theorem bottom {t : ℝ} (ht : t ∈ Ico (R q b l) 0) :
    West H P d (R q y l) t := by
  rw [T.shifted] at ht
  intro u hu
  obtain ⟨hx,hy⟩ := T.real.edge T.old T.bound hu
  rw [T.real.moved,sub_eq_add_neg,add_assoc (R p x w),
    ← C.over _ _ hx,← C.over _ _ hy]
  rcases lt_or_ge (roof p a w + t) 0 with h|h
  · rw [← add_assoc,T.real.adj]
    exact C.bottom l _ ⟨by linarith [ht.1],h⟩ u hu
  exact C.along w _ _ _ hx hy ⟨h,by linarith [ht.2]⟩

end TopStep
end PMix.Zip
