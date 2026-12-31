module

public import PCoeff.RainConflict
public import PCoeff.EdgeExcursion

/-! # Transport of empirical counts to any common base -/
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

namespace Rain
variable {F G : Set ℝ}


open Prism.Hinge.Strand

theorem induce (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (ha : a ∈ base y) (hb : a-d ∈ base y) (hu : Run p x f n d a) :
    ∃ m, Run q y (undo M f) m d a := by
  obtain ⟨U,hU,_,rfl⟩ := hu
  obtain ⟨V,rfl,hv⟩ := descend h hp hw ha hb hU
  exact ⟨V.length,V,hv,rfl,by rw [unfold_vector,cancel' h]⟩

theorem win (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (ha : a ∈ base y) (hb : b ∈ base y) (hd : 0 ≤ d) (he : d ≤ a) (hl : a+d ≤ b)
    (hu : Run p x f n d a) (hv : Run p x f m d b)
    (ht : Terminal q.top i) (hj : Terminal q.bottom j) :
    (y j ≤ y i → undo M f j ≤ undo M f i) ∧ (y i ≤ y j → undo M f i ≤ undo M f j) := by
  obtain ⟨_,h₀⟩ := induce h hp hw ha
    ⟨sub_nonneg.mpr he,(sub_le_self _ hd).trans_lt ha.2⟩ hu
  obtain ⟨_,h₁⟩ := induce h hp hw hb
    ⟨by linarith,(sub_le_self _ hd).trans_lt hb.2⟩ hv
  exact ⟨(comparison (h.valid hp) (h.width_iff.mp hw).1 h₀ ht hj hd).1,
    separated (h.valid hp) (h.width_iff.mp hw).1 h₀ h₁ hl ht hj hd⟩

end Rain
end Harbor
end RankBand
end PMix.Fixed
