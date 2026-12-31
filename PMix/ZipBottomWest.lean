module

public import PMix.ZipSides
public import PMix.ZipParts

/-! # Transport of the single new top cut -/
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

theorem top {t : ℝ} (ht : t ∈ Ico 0 (L q b l)) :
    West H P d (L q y l) t := by
  rw [T.shifted] at ht
  intro u hu
  obtain ⟨hx,hy⟩ := T.real.edge T.old T.bound hu
  rw [T.real.moved,sub_eq_add_neg,add_assoc (L p x w)]
  rcases lt_or_ge t (roof p a w) with h|h
  · exact C.along w _ _ _ hx hy ⟨ht.1,h⟩
  rw [← add_sub_cancel (roof p a w) t,C.over _ _ hx,C.over _ _ hy,
    ← add_assoc (R p x w),T.real.adj]
  exact C.top l _ ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩ u hu

end BottomStep
end PMix.Zip
