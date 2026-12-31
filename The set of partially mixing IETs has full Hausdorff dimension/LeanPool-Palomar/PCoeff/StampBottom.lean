module

public import PCoeff.StampKeep

/-! # Agreement on the moved top interval of a bottom victory -/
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
theorem Seen.bottom (h : Seen P A G p x z) (Z : PMix.Zip.Chart W.H P d p x z)
    (T : BottomStep p r₀ x a₀ z b₀ i j d)
    (hp : r₀.Valid) (hx : ∀ m, 0 < a₀ m)
    (hk : Keep G F r₀ a₀)
    (hs : ∀ u ∈ Ico 0 (a₀ j), L p x j+u ∈ G → L r₀ a₀ j+u ∈ F) :
    Seen P A F r₀ a₀ b₀ := by
  constructor
  · intro m u hu y hy he
    by_cases hm : m = j
    · subst m
      rcases lt_or_ge y (L p z i) with hl|hl
      · apply hk.left hp hx hu
        rw [T.real.moved,add_assoc] at he ⊢
        exact h.1 _ _ (T.real.part T.pos T.ne hu) _ ⟨hy.1,hl⟩ he
      apply hs _ hu
      let t := y - roof p z i
      have hy' : y = roof p z i + t := by unfold t;ring
      rw [hy',T.lift_loser Z hu] at he
      rw [T.shifted] at hy
      have ht : t ∈ Ico (R p z i) (L p z j) := by
        unfold t
        unfold roof at hy ⊢
        constructor <;> linarith only [hl,hy.2]
      rcases lt_or_ge t 0 with ht'|ht'
      · rw [← T.real.adj,add_assoc] at he ⊢
        exact h.2 _ _ (T.real.part T.pos T.ne hu) _ ⟨ht.1,ht'⟩ he
      exact h.1 _ _ (T.real.subset T.old _ hu) _ ⟨ht',ht.2⟩ he
    apply hk.left hp hx hu
    rw [T.real.lose _ hm] at he ⊢
    rw [T.aux.lose _ hm] at hy
    exact h.1 _ _ (T.real.subset T.old _ hu) _ hy he
  intro m u hu y hy he
  apply hk.right hp hx hu
  rw [T.real.win] at he ⊢
  rw [T.aux.win] at hy
  exact h.2 _ _ (T.real.subset T.old _ hu) _ hy he

end Stamp

end Defect

end PMix.Fixed
