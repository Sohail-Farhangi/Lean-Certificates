module

public import PCoeff.StampKeep

/-! # Agreement on the moved bottom interval of a top victory -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Stamp


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem Seen.top (h : Seen P A G p x z) (Z : PMix.Zip.Chart W.H P d p x z)
    (T : TopStep p r₀ x a₀ z b₀ i j d)
    (hp : r₀.Valid) (hx : ∀ m, 0 < a₀ m)
    (hk : Keep G F r₀ a₀)
    (hs : ∀ u ∈ Ico 0 (a₀ j), R p x j+u ∈ G → R r₀ a₀ j+u ∈ F) :
    Seen P A F r₀ a₀ b₀ := by
  constructor
  · intro m u hu y hy he
    apply hk.left hp hx hu
    rw [T.real.win] at he ⊢
    rw [T.aux.win] at hy
    exact h.1 _ _ (T.real.subset T.old _ hu) _ hy he
  intro m u hu y hy he
  by_cases hm : m = j
  · subst m
    rcases le_or_gt (R p z i) y with hl|hl
    · apply hk.right hp hx hu
      rw [T.real.moved,add_assoc] at he ⊢
      exact h.2 _ _ (T.real.part T.pos T.ne hu) _ ⟨hl,hy.2⟩ he
    apply hs _ hu
    rw [T.real.moved,add_assoc,← Z.over i _ (T.real.part T.pos T.ne hu),← add_assoc,
      T.real.adj] at he
    rw [T.shifted] at hy
    have ht : roof p z i + y ∈ Ico (R p z j) (L p z i) := by
      unfold roof at hy ⊢
      constructor <;> linarith only [hl,hy.1]
    rcases lt_or_ge (roof p z i + y) 0 with ht'|ht'
    · exact h.2 _ _ (T.real.subset T.old _ hu) _ ⟨ht.1,ht'⟩ he
    rw [← T.real.adj,add_assoc] at he ⊢
    exact h.1 _ _ (T.real.part T.pos T.ne hu) _ ⟨ht',ht.2⟩ he
  apply hk.right hp hx hu
  rw [T.real.lose _ hm] at he ⊢
  rw [T.aux.lose _ hm] at hy
  exact h.2 _ _ (T.real.subset T.old _ hu) _ hy he

end Stamp

end Defect

end PMix.Fixed
