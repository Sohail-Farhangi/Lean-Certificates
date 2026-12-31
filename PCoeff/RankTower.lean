module

public import PCoeff.RankDeck
public import PCoeff.ClockMass

/-! # The width of a tower separates any two of its floors -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}


variable {X : Fin k → ℝ}

theorem left_edge (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    {i j : Fin (n+1)} (ha : a = position q.top X w) (hi : i.val < (itinerary l w).length)
    (hj : j.val < (itinerary l w).length)
    (hn : i.val ≠ j.val) (he : (p.iet x)^[i.val] a ≤ (p.iet x)^[j.val] a) :
    X w ≤ (p.iet x)^[j.val] a - (p.iet x)^[i.val] a := by
  by_contra! ht
  let t := (p.iet x)^[j.val] a - (p.iet x)^[i.val] a
  have h₀ : a ∈ piece q.top X w := by
    rw [ha]; exact ⟨le_rfl,lt_add_of_pos_right _ ((h.width_iff.mp hw).1 _)⟩
  have h₁ : a+t ∈ piece q.top X w :=
    ⟨ha.symm.le.trans (le_add_of_nonneg_right (sub_nonneg.mpr he)),by rw [← ha]; exact add_lt_add_right ht _⟩
  have hh : (p.iet x)^[i.val] (a+t) = (p.iet x)^[j.val] a := by
    have hb := h.shift hp hw h₀ h₁ hi.le
    unfold t at *
    linarith only [hb]
  have hdis := h.level_disjoint hp hw (i:=w) (j:=w) hi hj (by simpa using hn)
  exact Set.disjoint_left.mp hdis ⟨_,h₁,hh⟩ ⟨_,h₀,rfl⟩

theorem tower_gap (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (hl : (itinerary l w).length = n+1) :
    Gap (deck (p.iet x) n (position q.top X w)) (X w) := by
  intro i j hij
  have hi : i.val < (itinerary l w).length := by rw [hl]; exact i.isLt
  have hj : j.val < (itinerary l w).length := by rw [hl]; exact j.isLt
  unfold deck
  rcases le_total ((p.iet x)^[i.val] (position q.top X w))
    ((p.iet x)^[j.val] (position q.top X w)) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact left_edge h hp hw rfl hi hj (Fin.val_injective.ne hij) he
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact left_edge h hp hw rfl hj hi (Fin.val_injective.ne hij.symm) he

end Rank

end Hinge

end Prism
end PMix.Fixed
