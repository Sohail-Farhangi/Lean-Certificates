module

public import PCoeff.BackMirror

/-! # Two-sided estimate for interior right corners -/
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

namespace Back


open Shape

def regular (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :=
  0 < corner p z i ∧ corner p z i < height p z i

theorem regular.here (hi : regular p z i) : inside p z i :=
  ⟨hi.1,hi.2.le⟩

theorem regular.there (hi : regular p z i) : inside (turn p) (-z) i := by
  rw [inside,other,Mirror.vertical]
  exact ⟨sub_pos.mpr hi.2,sub_le_self _ hi.1.le⟩

theorem paired (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ interior (cone p)) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hk : 0 ≤ K) (hg : rim p x f s ≤ |s|) (hij : i ≠ j)
    (hi : regular q z i) (hj : regular q z j) :
    let D := min (y i) |s| + min (y j) |s| - |s|
    min (corner q z i) (corner q z j) * D ≤ K * (|s|+volumeLoss p x f s) ∧
    min (height q z i - corner q z i) (height q z j - corner q z j) * D ≤
      K * (|s|+volumeLoss p x f s) := by
  refine ⟨(report h hp hw hz ht _).duel h hp hw hi.here hj.here hk hg hij,?_⟩
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-z) ∈ interior (cone (turn p)) := by
    rw [Mirror.mat,Matrix.mulVec_neg]
    exact flipped hz
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-z)) i ≤ K := by
    rw [Mirror.mat,Matrix.mulVec_neg,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have hr := Mirror.walk h
  have hd := Mirror.widths h hw
  have h' := (report hr (valid_turn hp) hd ha hb _).duel hr (valid_turn hp) hd
    hi.there hj.there hk hc hij
  rwa [other,other,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at h'

end Back

end Tide
end RankBand
end PMix.Fixed
