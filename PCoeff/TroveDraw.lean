module

public import PCoeff.TrovePools
public import PCoeff.TroveTied

/-! # Deducting a payment only from the current winner -/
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


namespace Trove
variable {F₀ : Fin k → ℝ}


def draw (F₀ : Fin k → ℝ) (w : Fin k) (b : ℝ) :=
  Function.update F₀ w (max 0 (F₀ w-b))

theorem Pools.draw (hc : Pools D T F₀ p (e::l) x z)
    (hp : p.Valid) (hd : 0 < D) (ht : 0 < T) (hs : Safe D T x (height p z))
    (he : Step p e q) (hw : WidthStep e x y)
    (ha : high D T p x (height p z) e.winner) :
    Pools D T (Trove.draw F₀ e.winner (x e.loser * height p z e.winner)) q l y (undo [e] z) := by
  intro r v u i j hl hv hu hi hb
  by_cases hn : i = e.winner
  · subst i
    rw [Trove.draw,Function.update_self]
    have h₀ : Walk p [e] q := .cons he (.nil q)
    have h₁ : Walk p ([e]++v) r := h₀.append hv
    have h₂ : Widths ([e]++v) x u := ⟨y,hw,hu⟩
    rw [← undo_append h₀ hv] at hb ⊢
    have h₃ := tied hp he.ends (ha.traits hp hd ht hs).1 h₁ h₂ hb.1
    rw [unchanged h₁ hp h₃]
    have hh := hc.initial hw.1 he.ends ha
    have ha' := width_mono hu e.winner
    rw [hw.2.2.1] at ha'
    refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    linarith only [hh,mul_le_mul_of_nonneg_right ha' (hs.1 e.winner).le]
  rw [Trove.draw,Function.update_of_ne hn]
  exact hc.next he hw hl hv hu hi hb

end Trove
end Bank
end Traverse
end PMix.Fixed
