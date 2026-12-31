module

public import PCoeff.FlintTower

/-! # Holding the path fixed makes the gap uniform in the widths -/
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

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


open Prism.Hinge.Rank

theorem InTower.gap (hw : InTower p M f i) (h : Walk p M q) (hp : p.Valid)
    (y : Fin k → ℝ) (hy : ∀ j, 0 < y j) :
    y i ≤ |height q (undo M f) ⬝ᵥ y| := by
  obtain ⟨A,U,B,hA,hu,hb,hv⟩ := hw
  let a := position q.top y i
  have ha : a ∈ piece q.top y i := ⟨le_rfl,lt_add_of_pos_right _ (hy i)⟩
  have hx : Widths M (product ℝ M *ᵥ y) y := h.width_iff.mpr ⟨hy,rfl⟩
  have hs := step_size h hp hx ha hA hv
  rw [Arc.dual (h.valid hp)] at hs
  have hn := List.length_pos_iff.mpr hu
  have hm := List.length_pos_iff.mpr hb
  let l := (itinerary M i).length
  have h₁ : A.length < l := by unfold l; rw [hA,List.length_append,List.length_append]; omega
  have h₂ : (A++U).length < l := by simp only [l,hA,List.length_append]; omega
  let m : Fin (l+1) := ⟨_,Nat.lt_succ_of_lt h₁⟩
  let n : Fin (l+1) := ⟨_,Nat.lt_succ_of_lt h₂⟩
  have he : m.val ≠ n.val := by
    change A.length ≠ (A++U).length
    rw [List.length_append]; omega
  have hgap := left_edge h hp hx (w:=i) (i:=m) (j:=n) (a:=a) rfl h₁ h₂ he
  have hgap' := left_edge h hp hx (w:=i) (i:=n) (j:=m) (a:=a) rfl h₂ h₁ he.symm
  dsimp only [m,n] at hgap hgap'
  rcases le_total 0 (height q (undo M f) ⬝ᵥ y) with h₀|h₀
  · rw [abs_of_nonneg h₀]
    linarith only [hs,hgap (by linarith only [hs,h₀])]
  rw [abs_of_nonpos h₀]
  linarith only [hs,hgap' (by linarith only [hs,h₀])]

end Flint
end Harbor
end RankBand
end PMix.Fixed
