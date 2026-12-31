module

public import PCoeff.TraversePrefix

/-! # A short return is decided by a pair of adjacent towers -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def path (l : List (Arrow (Fin k))) (i j : Fin k) (n : ℕ) :=
  (itinerary l i).drop n ++ itinerary l j

def cross (r : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :=
  piece r.top x i ∩ r.iet x ⁻¹' piece r.top x j

theorem cost_label (h : Walk p l r) (hp : p.Valid) (z : Fin k → ℝ) (j : Fin k) :
    cost (height p z) (itinerary l j) = height r (undo l z) j := by
  rw [cost,transported,dotProduct_mulVec,← undo_height h hp]
  exact cost_one _ _

theorem read_path (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hn : n < (itinerary l i).length) (ha : a ∈ cross r x i j) :
    follows p y (path l i j n) ((p.iet y)^[n] a) (r.iet x (r.iet x a)) := by
  have hg := read_letter h hp hw ha.1
  rw [← List.take_append_drop n (itinerary l i)] at hg
  obtain ⟨b,hb,hc⟩ := cut_word hg
  have he := ending hb
  rw [List.length_take,min_eq_left hn.le] at he
  rw [he]
  exact follow_add hc (read_letter h hp hw ha.2)

theorem at_floor (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hz : ∀ i, 0 < height p z i)
    (hs : height p z ⬝ᵥ f < height r (undo l z) j)
    (hn : n < (itinerary l i).length) (ha : a ∈ cross r x i j) :
    (p.iet y)^[n] a ∈ works p y f ↔ Accept p f (path l i j n) := by
  apply recognize hp hw.positive hz (read_path h hp hw hn ha)
  rw [path,cost_add,cost_label h hp]
  exact hs.trans_le (le_add_of_nonneg_left (cost_nn hz _))

end Traverse
end PMix.Fixed
