module

public import PCoeff.HarborStep
public import PCoeff.EdgeScale

/-! # Failure length over a fixed change of section -/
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

theorem along (h : Walk p M r) (hp : p.Valid) (hw : Widths M x y)
    (hs : ∀ i, |s| ≤ y i) (f : Fin k → ℝ) :
    volumeLoss p x (product ℝ M *ᵥ f) s ≤ 2^M.length * volumeLoss r y f s := by
  induction h generalizing x with
  | nil => simp [hw.2,product]
  | @cons p q r e l he h ih =>
    obtain ⟨w,h₁,hw⟩ := hw
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,
      ← Matrix.mulVec_mulVec,List.length_cons,pow_succ',mul_assoc]
    exact (one he hp h₁ ((hs _).trans (Edge.width_mono hw _)) _).trans
      (mul_le_mul_of_nonneg_left (ih (he.valid hp) hw) (by norm_num))

end Harbor
end RankBand
end PMix.Fixed
