module

public import PCoeff.BankCovers
public import PCoeff.BankHeight
public import PCoeff.BankTracking

/-! # No second withdrawal from the exceptional budget -/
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


theorem related (hp : Tracking D T p x z f)
    (hs : Simple p) (hl : Walk p l q) (hw : Widths l x y)
    (ha : high D T p x (height p z) w) (he : Ends p w o)
    (hb : high D T q y (height q (undo l z)) i) (hi : Ends q i j) :
    i = w ∧ height q (undo l z) w = height p z w := by
  have hq := hp.after hl hw
  have h₁ := hp.locks ha he
  have h₂ := hq.locks hb hi
  have h₃ : multiple p (product ℝ l *ᵥ undo l f) w := by rwa [cancel hl]
  obtain ⟨h₄,h₅⟩ := one_run hl hp.valid hs he hp.positive h₃ h₂
  exact ⟨h₄,unchanged hl hp.valid h₅ _⟩

theorem subtract (hp : Tracking D T p x z f) (hd : 0 < D) (ht : 0 < T)
    (hs : Simple p) (he : Step p e q) (hw : WidthStep e x y)
    (ha : high D T p x (height p z) e.winner)
    (hc : Covers D T E p (e::l) x z) :
    Covers D T (max 0 (E-x e.loser * height p z e.winner)) q l y (undo [e] z) := by
  intro r v u i j _ hv hu hi hb
  have h₀ : Walk p [e] q := .cons he (.nil q)
  have h₁ : Walk p ([e]++v) r := h₀.append hv
  have h₂ : Widths ([e]++v) x u := ⟨y,hw,hu⟩
  rw [← undo_append h₀ hv] at hb ⊢
  obtain ⟨rfl,heq⟩ := related hp hs h₁ h₂ ha he.ends hb hi

  have hr := hp.after h₁ h₂
  have hh := hc.initial hp.live he.ends ha
  rw [(ha.traits hp.valid hd ht hp.safe).2] at hh
  rw [(hb.traits hr.valid hd ht hr.safe).2,heq]
  have ha' := width_mono hu e.winner
  rw [hw.2.2.1] at ha'
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  linarith only [hh,mul_le_mul_of_nonneg_right ha' (hp.positive e.winner).le]

end Bank

end Traverse
end PMix.Fixed
