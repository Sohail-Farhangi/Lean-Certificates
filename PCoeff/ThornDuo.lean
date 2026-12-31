module

public import PCoeff.ThornTop

/-! # Paired dual estimates for all widths -/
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


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Shape

theorem turn_faithful (hf : Faithful p) : Faithful (turn p) := by
  intro v hv
  apply hf
  rwa [height_turn,neg_eq_zero] at hv

theorem duo (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : PMix.Window.Independent x) (hf : Faithful p)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hpz : ∀ i, 0 < height p (product ℝ l *ᵥ z) i) (hk : 0 ≤ K)
    (hd : 0 ≤ d) (f : Fin k → ℝ) (s : ℝ) :
    let n : ℕ := ⌊∑ i, f i⌋₊
    billRow y (clipped (Suspend.up q z) (n*K)) d ≤ (volumeLoss p x f s + n*d)*K ∧
    billRow y (clipped (dn q z) (n*K)) d ≤ (volumeLoss p x f s + n*d)*K := by
  refine ⟨top_cost h hp hw hi hf hz ht hpz hk hd f s,?_⟩
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ K := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : ∀ i, 0 < height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact hpz
  have h' := top_cost (Mirror.walk h) (valid_turn hp) (Mirror.widths h hw) hi
    (turn_faithful hf) ha hb hc hk hd f (-s)
  rwa [Mirror.upper,volumeLoss,Mirror.matched hp hw.positive] at h'

end Tide
end RankBand
end PMix.Fixed
