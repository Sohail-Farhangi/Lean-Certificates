module

public import PCoeff.CutStep
public import PCoeff.CoilClassification
public import PCoeff.HarborRim

/-! # The unrestricted boundary bound at any induced chart -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


def Fund (p : Rows (Fin k)) (x : Fin k → ℝ) :=
  ∀ e : ℝ, 0 < |e| → ∀ v : Fin k → ℝ, rim p x v e ≤ |e|

theorem Fund.walk (hf : Fund p x) (hp : p.Valid)
    (h : Walk p l q) (hw : Widths l x y) : Fund q y := by
  induction h generalizing x with
  | nil =>
    have he : x = y := by simpa [product] using hw.2
    rwa [← he]
  | @cons p r q a l ha h ih =>
    obtain ⟨w,h₁,h₂⟩ := hw
    apply ih (x:=w) _ (ha.valid hp) h₂
    intro e he v
    have hh := hf _ he (a.matrix ℝ *ᵥ v)
    rw [rim_step ha hp h₁] at hh
    exact (le_add_of_nonneg_right (show 0 ≤ share _ _ from measureReal_nonneg)).trans hh

theorem fund (hk : 4 ≤ k) (hp : Standard p) (hs : Solitary p)
    (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i) :
    Fund p x := fun _ he v ↦ (Coil.funded hk hp hs hp hx hi hz (abs_pos.mp he) v).1

end Lilt
end RankBand
end PMix.Fixed
