module

public import PCoeff.TideRows
public import PCoeff.TideClip

/-! # A separate unconditional boundary estimate on each row at any height -/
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

theorem clip_rows (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hk : 0 < K) (ha₀ : 0 ≤ a) (f : Fin k → ℝ) (s : ℝ) :
    billRow y (clipped (Suspend.up q z) a) |s| ≤ K * volumeLoss p x f s + a * rim p x f s ∧
    billRow y (clipped (dn q z) a) |s| ≤ K * volumeLoss p x f s + a * rim p x f s := by
  refine ⟨(report h hp hw hz ht _).clipped h hp hw hk ha₀ f,?_⟩
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ K := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) = rim p x f s := by
    rw [rim_both hp hw.positive,rim,Mirror.matched hp hw.positive,abs_neg]
    rfl
  have hr := Mirror.walk h
  have hd := Mirror.widths h hw
  have h' := (report hr (valid_turn hp) hd ha hb |-s|).clipped hr (valid_turn hp) hd hk ha₀ f
  rwa [Mirror.upper,hc,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at h'

end Tide
end RankBand
end PMix.Fixed
