module

public import PCoeff.BankAfter

/-! # What the budget argument uses at each cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


structure Current (D T : ℝ) (p : Rows (Fin k)) (x z f : Fin k → ℝ) : Prop where
  valid : p.Valid
  live : ∀ i, 0 < x i
  positive : ∀ i, 0 < height p z i
  safe : Safe D T x (height p z)
  locks : ∀ {w j}, high D T p x (height p z) w → Ends p w j → multiple p f w

structure Tracking (D T : ℝ) (p : Rows (Fin k)) (x z f : Fin k → ℝ) : Prop extends
    Current D T p x z f where
  later : ∀ {q l y}, Walk p l q → Widths l x y → Current D T q y (undo l z) (undo l f)

theorem Tracking.after (c : Tracking D T p x z f) (hl : Walk p l r)
    (hw : Widths l x y) : Tracking D T r y (undo l z) (undo l f) := by
  refine ⟨c.later hl hw,?_⟩
  intro q v X h hX
  rw [← undo_append hl h,← undo_append hl h]
  apply c.later (hl.append h)
  apply (hl.append h).width_iff.mpr
  obtain ⟨h₀,h₁⟩ := h.width_iff.mp hX
  refine ⟨h₀,?_⟩
  rw [product_append,← mulVec_mulVec,← h₁]
  exact (hl.width_iff.mp hw).2

theorem Control.current (c : Control D T p x z f s) (hd : 0 < D) (ht : 0 < T) :
    Current D T p x z f :=
  ⟨c.valid,c.live,c.positive,c.safe,fun ha he ↦
    ha.lock c.valid hd ht c.safe c.live he c.short c.loss⟩

theorem Control.tracking (c : Control D T p x z f s) (hd : 0 < D) (ht : 0 < T) :
    Tracking D T p x z f :=
  ⟨c.current hd ht,fun h hw ↦ (c.after h hw).current hd ht⟩

end Bank

end Traverse
end PMix.Fixed
