module

public import PCoeff.HarborFast
public import PCoeff.HarborExcept

/-! # A short first-return matching on all but one sector -/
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

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open Relay
open scoped Classical
variable {F H : Set ℝ}


def Paired (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) (n : ℕ) :=
  ∃ v : Fin k → Option (Fin k), Function.Injective v ∧
    ∀ i j, v i = some j → Fast p x d n i j

theorem of_rim (hp : p.Valid) (hx : ∀ i, 0 < x i) (hw : ∀ i, |s| ≤ x i)
    (hr : rim p x f s ≤ |s|) (he : volumeLoss p x f s < n * |s|) :
    Paired p x |s| n := by
  obtain ⟨v,hv,h₁⟩ := match_except _ (deficiency hp hx hw hr he)
  exact ⟨v,hv,fun i j h ↦ (Finset.mem_filter.mp (h₁ i j h)).2⟩

theorem paired (hp : p.Valid) (hx : ∀ i, 0 < x i) (hw : ∀ i, |s| ≤ x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hf : Prism.Faithful p) (he : volumeLoss p x f s < n * |s|) :
    Paired p x |s| n := by
  have hs := pos_of_mul_pos_right (lt_of_le_of_lt
    (show 0 ≤ volumeLoss p x f s from measureReal_nonneg) he) (Nat.cast_nonneg n)
  exact of_rim hp hx hw (budget hp hx hi hz hf (abs_pos.mp hs) f).1 he

end Harbor
end RankBand
end PMix.Fixed
