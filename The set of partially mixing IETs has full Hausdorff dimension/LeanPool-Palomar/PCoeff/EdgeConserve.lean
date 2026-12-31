module

public import PCoeff.EdgeEquality

/-! # The weighted endpoint formula survives a complete Rauzy word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


variable {s : ℝ}

def value (p : Rows (Fin k)) (x z v : Fin k → ℝ) (s : ℝ) :=
  weight p x z (good p x v s)

theorem single (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (z v : Fin k → ℝ) (hs : |s| ≤ y e.winner) :
    value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ v) s = value q y z v s := by
  rw [value,value,weight_step (h.cuts hp hw) hw h.1 (signed h hp _) (meas_good _ _ _ _)
    (equal_share h hp hw _ hs)]
  apply weight_congr (h.valid hp) (h.width_iff.mp hw).1
  intro t ht
  have hx : Widths [e] x y := ⟨y,hw,(h.width_iff.mp hw).1,rfl⟩
  simpa [product] using common (v:=v) (s:=s) (.cons h (.nil _)) hp hx ht

theorem width_mono (hw : Widths l x y) (i : Fin k) : y i ≤ x i := by
  induction l generalizing x with
  | nil => rw [hw.2]
  | cons e l ih =>
    obtain ⟨z,hz,hw⟩ := hw
    refine (ih hw).trans ?_
    by_cases he : i = e.winner
    · subst i; rw [hz.2.2.1]; exact sub_le_self _ (hz.1 _).le
    exact (hz.2.2.2 i he).le

theorem conserve (h : Walk p l q) (hp : p.Valid) (hx : Widths l x y)
    (z v : Fin k → ℝ) (hs : ∀ i, |s| ≤ y i) :
    value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) s = value q y z v s := by
  induction h generalizing x with
  | nil => rw [hx.2]; simp [product]
  | @cons p r q e l he h ih =>
    obtain ⟨u,hu,hw⟩ := hx
    have hm : |s| ≤ u e.winner := (hs _).trans (width_mono hw _)
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,
      ← mulVec_mulVec,single he hp hu _ _ hm]
    exact ih (he.valid hp) hw

end Edge

end PMix.Fixed
