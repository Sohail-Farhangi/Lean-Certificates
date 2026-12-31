module

public import PCoeff.CutStep
public import PCoeff.BankControl
public import PCoeff.EdgeEquality

/-! # Transport of failed starts back across a wide cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

theorem one (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hs : |s| ≤ y e.winner) (f : Fin k → ℝ) :
    volumeLoss p x (e.matrix ℝ *ᵥ f) s ≤ 2 * volumeLoss q y f s := by
  have ht := h.cuts hp hw
  have hy := (h.width_iff.mp hw).1
  let A := (good q y f s)ᶜ ∩ base y
  let B := (fun t ↦ t+stepShift p e x) ⁻¹' A
  have hc : (good p x (e.matrix ℝ *ᵥ f) s)ᶜ ∩ base x ⊆ A ∪ B := by
    rintro t ⟨hg,hi⟩
    rw [split_base ht hy (hw.1 _)] at hi
    rcases hi with hi|hi
    · exact Or.inl ⟨fun a ↦ hg ((good_step h hp hw hi).mpr a),hi⟩
    have hm := (moved_iff ht hw h.1).mp hi
    have hl : t+stepShift p e x ∈ base y := by
      rw [moved] at hm
      have hq := h.valid hp
      cases he : e.side with
      | top =>
        rw [he] at hm
        exact piece_subset_base hq.2.1 (fun i ↦ (hq.2.2 i).2) hy _ hm
      | bottom =>
        rw [he] at hm
        exact piece_subset_base hq.1 (fun i ↦ (hq.2.2 i).1) hy _ hm
    exact Or.inr ⟨fun a ↦ hg ((switched hp ht hw hi hs).mpr ((good_step h hp hw hl).mpr a)),hl⟩
  have h₀ : volume A ≠ ∞ := measure_ne_top_of_subset inter_subset_right (finite_base y)
  have h₁ : volume B = volume A := measure_preimage_add_right _ _ _
  have h₂ := (measureReal_mono hc
    (measure_union_lt_top h₀.lt_top (h₁ ▸ h₀.lt_top)).ne).trans (measureReal_union_le _ _)
  rw [two_mul]
  simpa only [volumeLoss,share,Measure.real,h₁,A] using h₂

end Harbor
end RankBand
end PMix.Fixed
