module

public import PCoeff.IslandFit
public import PCoeff.IslandEntry

/-! # Uniform constants for the three kinds of windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


theorem merge (T : Layout Q P K) (hs : SparseHits D h (plan Y Q P) ω)
    {ζ c r : ℝ} (hz : 0 < ζ) (ha : 0 < a) (he : 0 < η) (hc : 0 < c) (hr : 0 < r)
    (hx : AtEntry Q P K (height A h ω) D.B ζ a η)
    (hy : InRun Q P (height A h ω) D.B ζ c r) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Rescue Q P K (height A h ω) D.B u v := by
  have hf := D.frac
  have hd := D.rad
  refine ⟨min a (min c (D.a*ζ)),min η (min r D.η),by positivity,by positivity,?_⟩
  filter_upwards [hx,hy,beforeRun Y T hs hz] with m hm hi hp b n i h t ht
  have hl := h.fits
  rcases lt_or_ge (ζ*m) ((P i - b:ℕ):ℝ) with h₁|h₁
  · have hj := hp b n i h h₁ t ht
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)) hj).trans_le
      (Nat.cast_le.mpr (inc_hits _ _ _ ((min_le_right _ _).trans (min_le_right _ _)) le_rfl))
  rcases lt_or_ge (ζ*m) ((b - P i:ℕ):ℝ) with h₂|h₂
  · have hb : P i ≤ b := by
      by_contra! hh
      rw [Nat.sub_eq_zero_of_le hh.le,Nat.cast_zero] at h₂
      exact h₂.not_ge (by positivity)
    have hj := hi i _ h.room h₂
    rw [Nat.add_sub_of_le hb] at hj
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)) (hj t ht)).trans_le
      (Nat.cast_le.mpr (inc_hits _ _ _ ((min_le_right _ _).trans (min_le_left _ _)) (by omega)))
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    (hm b n i h h₁ h₂ t ht)).trans_le (Nat.cast_le.mpr (inc_hits _ _ _ (min_le_left _ _) le_rfl))

end Islands

end PMix.Fixed
