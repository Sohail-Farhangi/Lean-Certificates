module

public import PCoeff.TideDuel
public import PCoeff.MirrorStart

/-! # Cap-free estimates for both rows including narrow intervals -/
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

theorem pair_rows (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hk : 0 ≤ K) (hg : rim p x f s ≤ |s|) (hij : i ≠ j) :
    let D := min (y i) |s| + min (y j) |s| - |s|
    min (Suspend.up q z i) (Suspend.up q z j) * D ≤ K * volumeLoss p x f s ∧
    min (dn q z i) (dn q z j) * D ≤ K * volumeLoss p x f s := by
  refine ⟨(report h hp hw hz ht _).duel h hp hw (cone_walk h hp hz) hk hg hij,?_⟩
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ K := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have hr := Mirror.walk h
  have hd := Mirror.widths h hw
  have h' := (report hr (valid_turn hp) hd ha hb _).duel hr (valid_turn hp) hd
    (cone_walk hr (valid_turn hp) ha) hk hc hij
  rwa [Mirror.upper,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at h'

end Tide
end RankBand
end PMix.Fixed
