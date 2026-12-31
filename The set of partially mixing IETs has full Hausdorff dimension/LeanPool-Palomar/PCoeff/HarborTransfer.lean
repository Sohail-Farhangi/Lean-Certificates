module

public import PCoeff.HarborClock
public import PCoeff.HarborError

/-! # A macroscopic comparison has a macroscopic fixed-time witness -/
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

theorem transfer (h : Walk p M r) (hp : p.Valid) (ht : Absolute p)
    (hw : Widths M x y) (hs : ∀ i, |r.jump y ⬝ᵥ f| ≤ y i)
    (hz : ∀ i, height r z i ≤ 1) (hf : missed r y f < ∑ i, y i)
    (ha : a ≤ |r.jump y ⬝ᵥ f| * (height r z ⬝ᵥ f)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = (tick M ⬝ᵥ f) ∧ a ≤ |r.jump y ⬝ᵥ f| * (n:ℝ) ∧
      volume.real (errorSet p x n (r.jump y ⬝ᵥ f)) ≤ 2^M.length * missed r y f := by
  have he : (works r y f).Nonempty := by
    by_contra hn
    have hh := Set.not_nonempty_iff_eq_empty.mp hn
    rw [Traverse.missed,fails,hh,Set.sdiff_empty,base,Real.volume_real_Ico,sub_zero] at hf
    exact (le_max_left _ _).not_gt hf
  obtain ⟨_,_,U,hu,_,hv⟩ := he
  obtain ⟨h₁,h₂⟩ := clock h hp ht hz hv
  have h₃ : r.jump y ⬝ᵥ f = p.jump x ⬝ᵥ product ℝ M *ᵥ f := by
    rw [(h.width_iff.mp hw).2,transport_jump h hp]
  refine ⟨time M U,(List.length_pos_iff.mpr hu).trans_le (time_ge M U),?_,
    ha.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)),
    (error_le ht hp hw.positive h₃ h₁.symm).trans (missed_bound h hp hw hs)⟩
  rw [← h₁,tick,← Matrix.dotProduct_mulVec]
  simp [dotProduct]

end Harbor
end RankBand
end PMix.Fixed
